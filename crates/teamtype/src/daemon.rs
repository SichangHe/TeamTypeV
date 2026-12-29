// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::iter::repeat_with;
use std::path::{Path, PathBuf};
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use anyhow::{Context, Result};
use automerge::ChangeHash;
use automerge::{
    Patch,
    sync::{Message as AutomergeSyncMessage, State as SyncState},
};
use docstr::docstr;
use rand::RngExt;
use tokio::{
    sync::{broadcast, mpsc, oneshot},
    time::sleep,
    time::{Duration, Instant},
};
use tracing::{debug, error, info, warn};

use crate::config::{self, AppConfig};
use crate::conn_core;
use crate::disk_core::{
    Base, DisplacedAction, MergePlan, PendingRecovery, RemovedAction, displaced_action,
    merge_marks_pending, merge_plan, pending_recovery, removed_action, same_opt,
};
use crate::document::{self, Document, HISTORY_ID};
use crate::editor::{self, EditorId};
use crate::editor_connection::EditorConnection;
use crate::editor_protocol::{
    EditorProtocolMessageError, EditorProtocolMessageFromEditor, EditorProtocolMessageToEditor,
    IncomingMessage, JSONRPCId, JSONRPCResponse, OutgoingMessage,
};
use crate::git_forward;
use crate::named_edits::NamedEdits;
use crate::outbox::{EditorOutbox, MAX_WAITING_BYTES, PeerOutbox};
use crate::path::{AbsolutePath, FileUri, RelativePath};
use crate::peer;
use crate::pending_core;
use crate::perf;
use crate::sandbox;
use crate::trash;
use crate::types::{
    ComponentMessage, CursorId, CursorState, EphemeralMessage, FileTextDelta, PatchEffect,
    TextDelta,
};
use crate::watcher::WatcherEvent;
use crate::watcher::{Watcher, WatcherEventType};
use crate::wormhole::put_secret_address_into_wormhole;

// 🧑 "make it work for three or more people reliably"
/// One failed address lookup must not end a join: a live three-daemon trial lost a joiner that way.
pub(crate) const INITIAL_CONNECT_ATTEMPTS: usize = 5;
/// Document entries recording which displaced files were already merged into the document, so
/// that saving the document and recording the merge are one atomic step.
const MERGED_DIR: &str = ".teamtype/merged/";
/// Document entries holding the disk bytes last merged into the document while a file's write is
/// pending. Saved with the merge, they are the exact base for merging again after a kill. Each
/// daemon keeps its own under its `marker_owner`: the entries are part of the shared document, and
/// another daemon's marker, which describes its own files, would be a wrong base here.
const BASE_DIR: &str = ".teamtype/base/";
/// Exists while a first join has not yet received everything its sharer has, so that a daemon
/// stopped in between goes on as one. See `DocumentActor::joining`.
const JOINING_MARKER: &str = ".teamtypev/joining";

fn is_internal_entry(path: &RelativePath) -> bool {
    let name = path.display().to_string();
    *path == RelativePath::new(HISTORY_ID)
        || name.starts_with(MERGED_DIR)
        || name.starts_with(BASE_DIR)
        || name.starts_with(document::DISPLACED_PREFIX)
}

/// The entry for `path` that the daemon called `owner` keeps.
fn base_marker(owner: &str, path: &RelativePath) -> RelativePath {
    RelativePath::new(&format!("{}{}", base_marker_prefix(owner), hex(path)))
}

fn base_marker_prefix(owner: &str) -> String {
    format!("{BASE_DIR}{owner}/")
}

/// Whether a file that has a pending write was written before the daemon died, and `on_disk` is what
/// another program made of the `shared` text since then, not of the `base` before the write.
/// Taking it for a change of `base` would add what the write brought a second time. The daemon
/// cannot tell the two for sure; it takes the text of which `on_disk` has more, or else the closer.
fn was_written(base: Option<&[u8]>, shared: &str, on_disk: &[u8]) -> bool {
    let (Ok(base_text), Ok(on_disk)) = (
        std::str::from_utf8(base.unwrap_or_default()),
        std::str::from_utf8(on_disk),
    ) else {
        return false;
    };
    // Text of only one of the two that the disk has says most: only the write brings what
    // `shared` alone has, and it takes away what `base` alone has.
    if base.is_some() {
        let of_shared = own_text_on_disk(shared, base_text, on_disk);
        let of_base = own_text_on_disk(base_text, shared, on_disk);
        if of_shared != of_base {
            return of_shared > of_base;
        }
    }
    // Bytes that turning `from` into the disk's text deletes and inserts.
    let changed = |from: &str| {
        crate::types::checked_diff(from, on_disk).iter().fold(
            (0, 0),
            |(deleted, inserted), chunk| match chunk {
                dissimilar::Chunk::Equal(_) => (deleted, inserted),
                dissimilar::Chunk::Delete(text) => (deleted + text.len(), inserted),
                dissimilar::Chunk::Insert(text) => (deleted, inserted + text.len()),
            },
        )
    };
    let (since_write, since_base) = (changed(shared), changed(base_text));
    // Without a base, the other program may have made a file of its own with part of the text.
    since_write.0 + since_write.1 < since_base.0 + since_base.1
        && (base.is_some() || since_write.0 == 0)
}

/// The number of bytes of `text` that `other` lacks and the disk has.
fn own_text_on_disk(text: &str, other: &str, on_disk: &str) -> usize {
    // For each byte of `text`, whether `to` has it.
    let kept_in = |to: &str| {
        let mut kept = Vec::with_capacity(text.len());
        for chunk in crate::types::checked_diff(text, to) {
            match chunk {
                dissimilar::Chunk::Equal(part) => kept.resize(kept.len() + part.len(), true),
                dissimilar::Chunk::Delete(part) => kept.resize(kept.len() + part.len(), false),
                dissimilar::Chunk::Insert(_) => {}
            }
        }
        kept
    };
    kept_in(other)
        .into_iter()
        .zip(kept_in(on_disk))
        .filter(|&(in_other, on_disk)| !in_other && on_disk)
        .count()
}

/// Added to the error of a write of a shared file that stopped because the shared document could
/// not be saved first: the file itself is not at fault, and the cause follows it in the message.
#[derive(Debug)]
struct DocumentNotSaved;

impl fmt::Display for DocumentNotSaved {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "not written, because the shared document could not be saved first (it is tried again)"
        )
    }
}

fn could_not_save(error: &anyhow::Error) -> EditorProtocolMessageError {
    EditorProtocolMessageError {
        code: -1,
        message: format!("Could not save shared file: {error:#}"),
        data: None,
    }
}

/// Markers of older versions had no owner, so every daemon shared them.
fn is_ownerless_base_marker(path: &RelativePath) -> bool {
    path.display().to_string().starts_with(BASE_DIR) && path.components().count() == 3
}

/// A name for this directory's daemon that survives restarts, kept in `.teamtypev/marker-id`.
fn load_marker_owner(base_dir: &Path) -> String {
    let file = base_dir.join(".teamtypev/marker-id");
    // A copied `.teamtypev` carries the id of the original: two daemons with one id would make
    // different changes under one actor and sequence number. The id is tied to its directory.
    let here = std::fs::canonicalize(base_dir)
        .unwrap_or_else(|_| base_dir.to_path_buf())
        .display()
        .to_string();
    let random_id = || -> String {
        repeat_with(|| format!("{:02x}", rand::rng().random::<u8>()))
            .take(8)
            .collect()
    };
    match sandbox::read_file(base_dir, &file) {
        Ok(bytes) => {
            if let Ok(text) = String::from_utf8(bytes)
                && let Some((id, dir)) = text.split_once('\n')
                && dir == here
                && id.len() == 16
                && id.bytes().all(|byte| byte.is_ascii_hexdigit())
            {
                return id.to_owned();
            }
        }
        Err(error) if sandbox::is_not_found(&error) => {}
        Err(error) => {
            // The file may hold the id that this daemon's saved changes carry: a new id saved
            // over it would make the next start another author than the one of its changes.
            warn!("Could not read the marker id, using another for now: {error:#}");
            return random_id();
        }
    }
    let id = random_id();
    if let Err(error) = sandbox::write_file(base_dir, &file, format!("{id}\n{here}").as_bytes()) {
        warn!("Could not save the marker id: {error:#}");
    }
    id
}

fn merged_marker(token: &str) -> RelativePath {
    RelativePath::new(&format!("{MERGED_DIR}{token}"))
}
#[cfg(test)]
thread_local! {
    /// Test fault injection: pretend the process is killed after the save that precedes a swap.
    static KILL_BEFORE_SWAP: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
pub(crate) const INITIAL_CONNECT_RETRY_DELAY: Duration = Duration::from_secs(2);
/// Attempts go on for at least this long. A sharer that has just started has no published address
/// for some seconds, and until then every attempt fails at once.
const INITIAL_CONNECT_PATIENCE: Duration = Duration::from_secs(30);

pub const TEST_FILE_PATH: &str = "text";

// These messages are sent to the task that owns the document.
#[must_use]
pub enum DocMessage {
    GetContent {
        response_tx: oneshot::Sender<Option<document::Content>>,
    },
    FromEditor(EditorId, IncomingMessage),
    ToEditor(EditorId, OutgoingMessage),
    FromWatcher(WatcherEvent),
    /// Reads all files again, after another try of a save or of file writes that failed.
    RescanFiles,
    GitHeads {
        response_tx: oneshot::Sender<Vec<ChangeHash>>,
    },
    GitReady {
        heads: Vec<ChangeHash>,
        response_tx: oneshot::Sender<Result<bool>>,
    },
    GitStarted {
        heads: Vec<ChangeHash>,
        /// False for commands that only read the files: nothing is deferred while they run.
        defer: bool,
        response_tx: oneshot::Sender<Result<bool>>,
    },
    GitFinished {
        response_tx: oneshot::Sender<Result<()>>,
    },
    /// This document's history ID, and whether it has any files.
    HistoryId {
        response_tx: oneshot::Sender<(Option<String>, bool)>,
    },
    RandomEdit,
    ReceiveSyncMessage {
        message: AutomergeSyncMessage,
        state: SyncState,
        response_tx: oneshot::Sender<SyncState>,
    },
    NewPeer(PeerId, PeerOutbox),
    /// Asks for what to send to a peer next: the text, then the cursors that stand in it.
    GenerateSyncMessage {
        peer_id: PeerId,
        state: SyncState,
        response_tx: oneshot::Sender<(
            SyncState,
            Option<AutomergeSyncMessage>,
            Vec<EphemeralMessage>,
        )>,
    },
    NewEditorConnection(EditorId),
    /// Asks for what to send to an editor next. Answered once there is something; dropped once the
    /// editor is disconnected and nothing is left.
    NextForEditor(EditorId, oneshot::Sender<Vec<OutgoingMessage>>),
    /// The editor sends no more. It may still read.
    CloseEditorConnection(EditorId),
    /// Nothing can be written to the editor any more.
    LostEditor(EditorId),
    ReceiveEphemeral(EphemeralMessage),
    /// Disconnects every editor and takes no other. The sender is dropped once each has been
    /// written the answers to its edits; the document's task ends then.
    Stop(oneshot::Sender<()>),
}

impl DocMessage {
    /// A fixed name for the timing records; it never contains file names or content.
    fn kind(&self) -> &'static str {
        match self {
            Self::GetContent { .. } => "doc.GetContent",
            Self::FromEditor(..) => "doc.FromEditor",
            Self::ToEditor(..) => "doc.ToEditor",
            Self::FromWatcher(_) => "doc.FromWatcher",
            Self::RescanFiles => "doc.RescanFiles",
            Self::GitHeads { .. } => "doc.GitHeads",
            Self::GitReady { .. } => "doc.GitReady",
            Self::GitStarted { .. } => "doc.GitStarted",
            Self::GitFinished { .. } => "doc.GitFinished",
            Self::HistoryId { .. } => "doc.HistoryId",
            Self::RandomEdit => "doc.RandomEdit",
            Self::ReceiveSyncMessage { .. } => "doc.ReceiveSyncMessage",
            Self::NewPeer(..) => "doc.NewPeer",
            Self::GenerateSyncMessage { .. } => "doc.GenerateSyncMessage",
            Self::NewEditorConnection(_) => "doc.NewEditorConnection",
            Self::NextForEditor(..) => "doc.NextForEditor",
            Self::CloseEditorConnection(_) => "doc.CloseEditorConnection",
            Self::LostEditor(_) => "doc.LostEditor",
            Self::ReceiveEphemeral(_) => "doc.ReceiveEphemeral",
            Self::Stop(_) => "doc.Stop",
        }
    }
}

impl fmt::Debug for DocMessage {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let repr = match self {
            Self::GetContent { .. } => "GetContent".to_string(),
            Self::FromEditor(id, m) => format!("FromEditor({id}, {m:?})"),
            Self::ToEditor(id, m) => format!("ToEditor({id}, {m:?})"),
            Self::FromWatcher(e) => format!("FromWatcher({e:?}"),
            Self::RescanFiles => "RescanFiles".to_string(),
            Self::GitHeads { .. } => "GitHeads".to_string(),
            Self::GitReady { .. } => "GitReady".to_string(),
            Self::GitStarted { .. } => "GitStarted".to_string(),
            Self::GitFinished { .. } => "GitFinished".to_string(),
            Self::HistoryId { .. } => "HistoryId".to_string(),
            Self::RandomEdit => "RandomEdit".to_string(),
            Self::ReceiveSyncMessage { .. } => "ReceiveSyncMessage".to_string(),
            Self::NewPeer(id, _) => format!("NewPeer({id})"),
            Self::GenerateSyncMessage { .. } => "GenerateSyncMessage".to_string(),
            Self::NewEditorConnection(id) => format!("NewEditorConnection({id})"),
            Self::NextForEditor(id, _) => format!("NextForEditor({id})"),
            Self::CloseEditorConnection(id) => format!("CloseEditorConnection({id})"),
            Self::LostEditor(id) => format!("LostEditor({id})"),
            Self::ReceiveEphemeral(m) => format!("ReceiveEphemeral({m:?})"),
            Self::Stop(_) => "Stop".to_string(),
        };
        write!(f, "{repr}")
    }
}

type DocMessageSender = mpsc::Sender<DocMessage>;
type DocChangedSender = broadcast::Sender<()>;
type DocChangedReceiver = broadcast::Receiver<()>;
/// One connection to a peer.
pub type PeerId = usize;

/// The files the shared document changed but the disk may not reflect yet (see
/// `DocumentActor::mark_pending`). The daemon decides from the in-memory list; the file
/// `.teamtypev/pending-writes` is its copy for the next run. A copy that kept a record of a
/// finished write would give the next run a base older than what the document already merged,
/// and the same outside change would be merged a second time. The transitions are verified in
/// `pending_core`.
type PendingWrites = pending_core::Pending<RelativePath, Vec<u8>>;

/// How the last try to save the document ended.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LastSave {
    None,
    /// The next save only adds the changes since then.
    Worked,
    /// The document holds something that could not be saved. Until a retry works, nothing that
    /// follows from the document goes to an editor, a peer or a file.
    Failed,
}

/// This Actor is responsible for applying changes to the document asynchronously.
///
/// Any `DocMessage` that is emitted via `DocumentActorHandle` should have an effect eventually.
#[must_use]
#[expect(clippy::struct_excessive_bools)]
pub struct DocumentActor {
    doc_message_rx: mpsc::Receiver<DocMessage>,
    doc_changed_ping_tx: DocChangedSender,
    editor_connections: HashMap<EditorId, EditorConnection>,
    named_edits: NamedEdits<RelativePath>,
    /// Also of editors that were disconnected but have not taken everything yet: one that lacked
    /// the answer to an edit would send it again, or give the text up, when it reconnects.
    editor_outboxes: HashMap<EditorId, EditorOutbox>,
    /// The daemon stops, which its sender waits for.
    stopping: Option<oneshot::Sender<()>>,
    peers: HashMap<PeerId, PeerOutbox>,
    ephemeral_states: HashMap<CursorId, EphemeralMessage>,
    /// The Document is the main I/O managed resource of this actor.
    crdt_doc: Document,
    app_config: AppConfig,
    /// The shared directory as it was at the start: see `base_is_gone`.
    base_id: Option<sandbox::DirectoryId>,
    /// The shared directory is no longer the one this daemon started in; it does nothing more.
    base_lost: bool,
    last_save: LastSave,
    persist: bool,
    pending: std::cell::RefCell<PendingWrites>,
    /// The startup scan is done. From then on, a file on disk that the daemon has no record of
    /// is new (created outside while the daemon runs), not older than the document.
    started: bool,
    /// A first join that has not yet received everything its sharer has. Until then no file of
    /// the directory is made a shared file: the sharer may have a file of the same name, which
    /// wins. See `set_aside_differing_files`.
    joining: bool,
    /// Names this daemon's entries in `.teamtype/base/`, read from `.teamtypev/marker-id` on first
    /// use.
    marker_owner: std::cell::OnceCell<String>,
    /// Files an editor has open. Kept on disk too: after a crash, files an editor saved itself may
    /// be ahead of the saved document on disk.
    files_open_in_editors: HashSet<RelativePath>,
    /// Last bytes read or written, used as the base of concurrent disk edits.
    disk_content: HashMap<RelativePath, Vec<u8>>,
    disk_edits: Vec<ComponentMessage>,
    git_running: bool,
    deferred_writes: HashSet<RelativePath>,
    deferred_removals: HashSet<RelativePath>,
    /// While `Some`, written files whose pending records are cleared together at the end.
    unmark_batch: Option<Vec<RelativePath>>,
    /// Displaced files whose bytes are merged into the document but not yet saved with it.
    displaced_unsaved: Vec<PathBuf>,
    /// Entries put in the trash so far; makes their names unique.
    trash_count: u64,
    /// Test fault injection: pretend the process is killed right after a save, before the
    /// displaced files it covers are cleaned up.
    #[cfg(test)]
    kill_before_displaced_cleanup: Option<()>,

    /// Test hook: `Some(n)` lets `n` more `persist` calls succeed, then they fail.
    #[cfg(test)]
    persist_successes_left: Option<usize>,
}

/// Whether the program ends at once when a document task finds that its shared directory is no
/// longer the one it started in (`DocumentActor::base_is_gone`).
static END_PROGRAM_WHEN_DIRECTORY_IS_LOST: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// For a program that is the daemon and nothing else: when the shared directory is lost, it
/// ends there and then (exit code 1), before any other task writes below the old path. Without
/// this the document task only stops handling messages, as a program that hosts it may want.
pub fn end_program_when_directory_is_lost() {
    END_PROGRAM_WHEN_DIRECTORY_IS_LOST.store(true, Ordering::Relaxed);
}

impl DocumentActor {
    fn new(
        doc_message_rx: mpsc::Receiver<DocMessage>,
        doc_changed_ping_tx: DocChangedSender,
        app_config: AppConfig,
        init: bool,
        is_host: bool,
        persist: bool,
    ) -> Self {
        // If there is a persisted version in base_dir/.teamtypev/doc, load it.
        // TODO: Pull out ".teamtypev" string into a constant.
        let persistence_file = app_config.base_dir.join(".teamtypev/doc");
        let mut persistence_file_exists = sandbox::exists(&app_config.base_dir, &persistence_file)
            .expect("Could not check for the existence of the persistence file");

        let load_crdt_doc = persistence_file_exists && !init && persist;
        let mut document_loaded = false;
        let crdt_doc = if load_crdt_doc {
            debug!(
                "Loading persisted CRDT document from '{}'.",
                persistence_file.display()
            );
            let bytes = sandbox::read_file(&app_config.base_dir, &persistence_file)
                .unwrap_or_else(|_| panic!("Could not read file '{}'", persistence_file.display()));
            let load_timer = perf::timer("doc.load");
            let loaded = Document::try_load(&bytes);
            load_timer.done(&[
                ("bytes", bytes.len() as u64),
                ("ok", u64::from(loaded.is_ok())),
            ]);
            document_loaded = loaded.is_ok();
            loaded.unwrap_or_else(|error| {
                // Never crash-loop on a damaged save: keep it for inspection and start empty.
                error!("Persisted document is unreadable ({error:#}); setting it aside.");
                let _ = sandbox::rename_file(
                    &app_config.base_dir,
                    &persistence_file,
                    &app_config.base_dir.join(".teamtypev/doc.corrupt"),
                );
                // There is no saved document any more: the records beside it are void.
                persistence_file_exists = false;
                Document::default()
            })
        } else {
            Document::default()
        };
        let (records_apply, records_void) =
            pending_core::start_records(persist, init, document_loaded);
        debug!("Loading CRDT document completed.");
        let mut crdt_doc = crdt_doc;
        if let Some(username) = &app_config.username {
            crdt_doc.set_label(username);
        }
        let marker_owner = std::cell::OnceCell::new();
        if persist {
            // Read once: a file that is deleted later must not make another id.
            let owner = marker_owner.get_or_init(|| load_marker_owner(&app_config.base_dir));
            // The same actor across restarts: the daemon knows which text objects it made, and
            // never makes two different changes under one actor and sequence number (it saves a
            // change before sending it).
            crdt_doc.set_actor_from_hex(owner);
        }

        let mut s = Self {
            doc_message_rx,
            doc_changed_ping_tx,
            editor_connections: HashMap::default(),
            named_edits: NamedEdits::new(),
            editor_outboxes: HashMap::default(),
            stopping: None,
            peers: HashMap::default(),
            ephemeral_states: HashMap::default(),
            base_id: sandbox::pin_base_dir(&app_config.base_dir),
            base_lost: false,
            app_config,
            crdt_doc,
            last_save: LastSave::None,
            persist,
            started: false,
            joining: false,
            // A fresh start takes the files as they are: records of an earlier run are void. So
            // are records without a saved document to load them for; left in the file, the next
            // save of the document would make them look like its records.
            pending: std::cell::RefCell::new(PendingWrites::new(records_void)),
            marker_owner,
            files_open_in_editors: HashSet::default(),
            disk_content: HashMap::new(),
            disk_edits: Vec::new(),
            git_running: false,
            deferred_writes: HashSet::new(),
            deferred_removals: HashSet::new(),
            unmark_batch: None,
            displaced_unsaved: Vec::new(),
            trash_count: 0,
            #[cfg(test)]
            kill_before_displaced_cleanup: None,
            #[cfg(test)]
            persist_successes_left: None,
        };
        git_forward::remove_old_hook(&s.app_config.base_dir);
        for path in s.crdt_doc.files() {
            if (git_forward::excluded(&path) && !is_internal_entry(&path))
                || is_ownerless_base_marker(&path)
            {
                s.crdt_doc.remove_file(&path);
            }
        }
        if is_host
            && s.current_file_content(&RelativePath::new(HISTORY_ID))
                .is_none()
        {
            // Starts with a byte that is invalid UTF-8, so that it is stored as bytes.
            let mut id = vec![0xFF];
            id.extend(
                repeat_with(|| format!("{:02x}", rand::rng().random::<u8>()))
                    .take(16)
                    .collect::<String>()
                    .bytes(),
            );
            s.crdt_doc
                .set_file(document::Content::Bytes(id), &RelativePath::new(HISTORY_ID));
        }

        s.joining = !is_host && s.starts_or_continues_first_join();
        if persistence_file_exists && persist {
            if records_apply {
                s.check_files_left_open();
                let pending_before = s.load_pending();
                s.pending.borrow_mut().load(pending_before.clone());
                s.restore_removed();
                s.drop_staged_displaced();
                s.apply_pending_writes();
                s.recover_displaced(&pending_before);
                s.drop_base_markers_without_record();
            }
            s.read_current_content_from_dir(init);
            // The base of a pending record is the file as the saved document knows it: what the
            // scan merged from the files is saved before any record is written. Otherwise a
            // crash right after the next record made the restart after it take the file for
            // unchanged, and write the older saved text over what was merged here.
            let _ = s.persist();
        } else if is_host {
            s.read_current_content_from_dir(true);
            if persist {
                // A failure is tried again, and nothing leaves the daemon until it works.
                let _ = s.persist();
            }
        }
        s.started = true;

        s
    }

    /// If any editor owns the file, it means that the daemon doesn't have ownership.
    #[must_use]
    fn owns(&self, file_path: &RelativePath) -> bool {
        let sessions: Vec<_> = self
            .editor_connections
            .values()
            .map(EditorConnection::sessions)
            .collect();
        !conn_core::held_by_any(&sessions, file_path.as_bytes())
    }

    /// Whether the path of the shared directory no longer leads to the directory the daemon
    /// started in: it was moved or its disk went away, and the path is missing or names another
    /// directory (an empty mount point, a fresh copy). Every file would then look deleted or
    /// changed, and the others would get that as this user's doing. Also when it could not be
    /// told at the start which directory that is.
    fn base_is_gone(&self) -> bool {
        self.base_id.is_none() || sandbox::directory_id(&self.app_config.base_dir) != self.base_id
    }

    /// Stops for good when the shared directory is gone: no message is handled any more, so
    /// nothing more is read, written, saved or sent, also not what a handler made of the
    /// missing files before this was noticed. Whether it stopped.
    fn stop_if_base_is_gone(&mut self) -> bool {
        if !self.base_lost && self.base_is_gone() {
            self.base_lost = true;
            error!(
                "'{}' is no longer the directory that TeamTypeV was started in: it was moved or replaced, or its disk went away. TeamTypeV stops here, so that nobody's files are deleted or overwritten because of it. Start it again in the directory, where it is now.",
                self.app_config.base_dir.display()
            );
            if END_PROGRAM_WHEN_DIRECTORY_IS_LOST.load(Ordering::Relaxed) {
                std::process::exit(1);
            }
        }
        self.base_lost
    }

    fn handle_message(&mut self, message: DocMessage) {
        if self.stop_if_base_is_gone() {
            return;
        }
        self.handle_checked_message(message);
        // The directory may have gone while the message was handled: then nothing that this message
        // made of it is saved or sent, nor is another message handled.
        if !self.stop_if_base_is_gone() {
            self.save_and_hand_over();
        }
    }

    fn handle_checked_message(&mut self, message: DocMessage) {
        debug!("Handling doc message: {message:?}");
        // Proof assumption (verification/editor_conn_proof): nothing is queued when a message is
        // handled, so deltas reach editors in the order the document changed. Startup (loading,
        // crash recovery) can leave edits queued before the first message, so flush them first.
        self.send_disk_edits();
        match message {
            DocMessage::GetContent { response_tx } => {
                response_tx
                    .send(
                        self.current_file_content(&RelativePath::new(TEST_FILE_PATH))
                            .cloned(),
                    )
                    .expect("Failed to send content to response channel");
            }
            DocMessage::RandomEdit => {
                let delta = self.random_delta();
                let message = ComponentMessage::Edit {
                    file_path: RelativePath::new(TEST_FILE_PATH),
                    delta,
                };
                self.process_component_message(None, &message);
            }
            DocMessage::FromEditor(editor_id, message) => {
                self.handle_message_from_editor(editor_id, message);
            }
            DocMessage::ToEditor(editor_id, message) => {
                self.put_for_editor(editor_id, message);
            }
            DocMessage::FromWatcher(watcher_event) => {
                self.handle_watcher_event(&watcher_event);
            }
            DocMessage::RescanFiles => {
                let _ = self.retry_save();
                if !self.git_running {
                    self.retry_removals();
                }
                self.read_current_content_from_dir(false);
                if !self.git_running {
                    let paths = std::mem::take(&mut self.deferred_writes);
                    self.write_files_batched(paths);
                }
            }
            DocMessage::GitHeads { response_tx } => {
                self.read_current_content_from_dir(false);
                let _ = response_tx.send(self.get_heads());
            }
            DocMessage::GitReady { heads, response_tx } => {
                let ready = self.crdt_doc.has_changes(&heads);
                let result = if ready && !self.git_running {
                    self.flush_git_files().map(|()| true)
                } else {
                    Ok(ready)
                };
                let _ = response_tx.send(result);
            }
            DocMessage::GitStarted {
                heads,
                defer,
                response_tx,
            } => {
                let result = self.start_git(&heads, defer);
                let _ = response_tx.send(result);
            }
            DocMessage::GitFinished { response_tx } => {
                let result = self.finish_git();
                let _ = response_tx.send(result);
            }
            DocMessage::HistoryId { response_tx } => {
                let id = self.crdt_doc.history_id();
                let has_files = self
                    .crdt_doc
                    .files()
                    .iter()
                    .any(|path| !git_forward::excluded(path));
                let _ = response_tx.send((id, has_files));
            }
            DocMessage::ReceiveSyncMessage {
                message,
                state: mut peer_state,
                response_tx,
            } => {
                let heads_before_sync_message = self.get_heads();

                let timer = perf::timer("sync.apply");
                let patches = self.apply_sync_message_to_doc(message, &mut peer_state);
                timer.done(&[("patches", patches.len() as u64)]);

                let patch_effects = PatchEffect::from_crdt_patches(&patches);
                // Before any save of the document that includes these changes.
                let timer = perf::timer("sync.mark_pending");
                self.mark_pending(patch_effects.iter().filter_map(|effect| match effect {
                    PatchEffect::FileChange(delta) => Some(delta.file_path.clone()),
                    PatchEffect::FileRemoval(path) | PatchEffect::FileBytes(path, _) => {
                        Some(path.clone())
                    }
                    PatchEffect::NoEffect => None,
                }));
                timer.done(&[("effects", patch_effects.len() as u64)]);
                if self.joining {
                    self.set_aside_differing_files();
                }
                let timer = perf::timer("sync.effects");

                let mut file_deltas = vec![];
                // Files whose new content is written after all effects, once each: a file that a
                // peer created is reported as a removal (a new text object) and then as edits.
                let mut rewrite: HashSet<RelativePath> = HashSet::new();

                for patch_effect in patch_effects {
                    match patch_effect {
                        PatchEffect::FileChange(file_text_delta) => {
                            file_deltas.push(file_text_delta);
                        }
                        PatchEffect::FileRemoval(file_path) => {
                            let owned = self.owns(&file_path);
                            let plan = removal_plan(
                                git_forward::excluded(&file_path),
                                owned,
                                owned && self.crdt_doc.file_exists(&file_path),
                                self.git_running,
                            );
                            if plan == RemovalPlan::Skip {
                                continue;
                            }
                            if plan == RemovalPlan::Rewrite {
                                // A peer's file of the same name replaced ours; no further
                                // patch arrives for it if it is empty.
                                rewrite.insert(file_path);
                            } else if plan == RemovalPlan::Defer {
                                info!("Removing file {file_path}.");
                                self.deferred_removals.insert(file_path);
                            } else if plan == RemovalPlan::RemoveOrMerge {
                                info!("Removing file {file_path}.");
                                if let Some(bytes) = self.unhandled_outside_write(&file_path) {
                                    // Changed on disk while a peer deleted it: the edit wins and is
                                    // shared again (as on restart, `apply_pending_writes`).
                                    self.merge_disk_content(&file_path, bytes);
                                } else {
                                    self.remove_disk_file(&file_path);
                                }
                            } else {
                                // At least one editor has the file open. We want to allow it to
                                // keep editing it. Conceptually, we want to treat the file as
                                // still there, but send deltas to the editor to make it empty.

                                // Delete all previous file_deltas touching that file. After the
                                // deletion, they are now irrelevant to the editor. And it's easier
                                // for us to find out the file's content directly before the sync
                                // message was applied.
                                file_deltas.retain(|d| d.file_path != file_path);

                                let content_before_sync_message = self
                                    .file_content_at(&file_path, &heads_before_sync_message)
                                    .unwrap_or_default();

                                // Proof assumption: what we delete is what every editor holds.
                                #[cfg(test)]
                                for connection in self.editor_connections.values() {
                                    if let Some(text) = connection.server_text(&file_path) {
                                        assert_eq!(
                                            text, content_before_sync_message,
                                            "editor text differs from the text before the sync message"
                                        );
                                    }
                                }

                                // Create a delta that deletes all the previous content.
                                let mut text_delta = TextDelta::default();
                                text_delta.delete(content_before_sync_message.chars().count());
                                let delta = FileTextDelta {
                                    file_path: file_path.clone(),
                                    delta: text_delta,
                                };
                                file_deltas.push(delta);

                                // If the file doesn't exist anymore after the sync message was
                                // applied (which is now!), we'd like it to be there again. So
                                // re-create an empty version.
                                if self.crdt_doc.file_exists(&file_path) {
                                    // If the file is still there, the upcoming patches of the sync
                                    // message will re-add it for us. In that case, we don't want
                                    // to touch it in the doc, because we will send the
                                    // modifications to the editors, and these contents should be
                                    // consistent. So we don't need to do anything.
                                } else {
                                    info!(
                                        "Peer deleted {file_path}, but you have it open in an editor. Bringing back an empty version."
                                    );
                                    self.crdt_doc.update_text("", &file_path);
                                }
                            }
                        }
                        PatchEffect::FileBytes(file_path, _) => {
                            self.invalidate_editor_file(&file_path);
                            self.write_file(&file_path);
                        }
                        PatchEffect::NoEffect => {}
                    }
                }

                // Texts that this daemon's peers' files displaced: saved in files of their own.
                for copy in self.crdt_doc.take_conflict_copies() {
                    self.write_file(&copy);
                }
                timer.done(&[]);
                let timer = perf::timer("sync.write_files");
                self.write_files_changed_in_file_deltas(&file_deltas, rewrite);
                timer.done(&[("deltas", file_deltas.len() as u64)]);

                let timer = perf::timer("sync.broadcast");
                for file_text_delta in &file_deltas {
                    let message = ComponentMessage::Edit {
                        file_path: file_text_delta.file_path.clone(),
                        delta: file_text_delta.delta.clone(),
                    };
                    self.broadcast_to_editors(None, &message);
                }
                timer.done(&[("editors", self.editor_connections.len() as u64)]);

                if self.joining {
                    self.finish_joining_if_caught_up(&peer_state);
                }
                if response_tx.send(peer_state).is_err() {
                    warn!("Failed to send peer state in response to ReceiveSyncMessage.");
                }
            }
            DocMessage::NewPeer(peer_id, mut outbox) => {
                // Only the cursors of this daemon's editors: those of other daemons may be of
                // people who left without a word.
                for editor_id in self.editor_connections.keys() {
                    if let Some(cursor) = self.ephemeral_states.get(&self.cursor_id(*editor_id)) {
                        outbox.put(cursor.clone());
                    }
                }
                self.peers.insert(peer_id, outbox);
            }
            DocMessage::GenerateSyncMessage {
                peer_id,
                state: mut peer_state,
                response_tx,
            } => {
                // A change must be on disk before a peer can have it. Otherwise a crash loses
                // the change here while the peer keeps it, and the restart reads the same text
                // from the file as a new change: both then survive and the text is doubled.
                // When saving fails nothing is sent: the peer would have changes this daemon
                // loses with a crash. The save that works again pings the peers.
                let saved = !self.persist || self.persist().is_ok();
                let message = if saved {
                    self.crdt_doc.generate_sync_message(&mut peer_state)
                } else {
                    None
                };
                // A cursor waits until the text it stands in is on the way: Automerge may need
                // several messages for it. Otherwise the peer draws it in the older text, where
                // it stays until its owner moves it again.
                let cursors = match self.peers.get_mut(&peer_id) {
                    Some(outbox)
                        if saved && !outbox.is_empty() && self.crdt_doc.all_sent(&peer_state) =>
                    {
                        outbox.take()
                    }
                    _ => vec![],
                };

                if response_tx.send((peer_state, message, cursors)).is_err() {
                    warn!(
                        "Failed to send peer state and sync message in response to GenerateSyncMessage."
                    );
                }
            }
            DocMessage::NewEditorConnection(id) if self.stopping.is_some() => {
                debug!("Refusing editor #{id}, as the daemon stops.");
            }
            DocMessage::NewEditorConnection(id) => {
                self.editor_connections.insert(
                    id,
                    EditorConnection::new(self.cursor_id(id), self.app_config.clone()),
                );
                self.editor_outboxes.insert(id, EditorOutbox::default());

                // Send all known cursor states to editor.
                for (cursor_id, ephemeral_message) in self.ephemeral_states.clone() {
                    let message = ComponentMessage::Cursor {
                        cursor_id,
                        cursor_state: ephemeral_message.cursor_state,
                    };
                    self.send_to_editor(id, &message);
                }
            }
            DocMessage::NextForEditor(editor_id, response_tx) => {
                if let Some(outbox) = self.editor_outboxes.get_mut(&editor_id) {
                    outbox.ask(response_tx);
                }
            }
            DocMessage::CloseEditorConnection(editor_id) => {
                self.close_editor(editor_id);
            }
            DocMessage::LostEditor(editor_id) => {
                self.close_editor(editor_id);
                self.editor_outboxes.remove(&editor_id);
            }
            DocMessage::ReceiveEphemeral(ephemeral_message) => {
                self.react_to_ephemeral_message(ephemeral_message);
            }
            DocMessage::Stop(stopped) => {
                let _ = self.retry_save();
                self.stopping = Some(stopped);
                let ids: Vec<EditorId> = self.editor_connections.keys().copied().collect();
                for id in ids {
                    self.close_editor(id);
                }
            }
        }
    }

    fn close_editor(&mut self, editor_id: EditorId) {
        self.editor_connections.remove(&editor_id);
        self.release_files();

        let cursor_id = self.cursor_id(editor_id);
        debug!("Deleting cursor {cursor_id}.");
        self.maybe_delete_cursor_position(&cursor_id);
    }

    /// Ends the handling of a message: disconnects editors that do not read, saves what the message
    /// changed, and hands each editor that can take it what follows from that. The only place that
    /// disconnects an editor, so that it stays connected while a message is handled.
    fn save_and_hand_over(&mut self) {
        let max_bytes = self
            .app_config
            .max_waiting_bytes
            .unwrap_or(MAX_WAITING_BYTES);
        self.send_disk_edits();
        while let Some(id) = self
            .editor_connections
            .keys()
            .copied()
            .find(|id| self.editor_outboxes[id].is_stuck(max_bytes))
        {
            warn!("Editor #{id} does not read what it is sent. Disconnecting it.");
            self.close_editor(id);
            self.send_disk_edits();
        }
        debug_assert_eq!(self.disk_edits.len(), 0);

        let saved = !self.persist || self.persist().is_ok();
        for outbox in self.editor_outboxes.values_mut() {
            outbox.hand_over(saved);
        }
        self.editor_outboxes
            .retain(|id, outbox| self.editor_connections.contains_key(id) || !outbox.is_written());
        self.peers.retain(|_, outbox| outbox.is_connected());
    }

    // 🧑 "make it work for three or more people reliably"
    /// Saves the document. Runs before every file write, so that a daemon killed at any moment
    /// restarts with a document at least as new as its files. With files newer than the document,
    /// the daemon shared their text again and a live trial showed duplicated lines for everyone.
    ///
    /// After a save that failed, only `retry_save` tries again: it writes the whole document.
    fn persist(&mut self) -> Result<()> {
        if self.last_save == LastSave::Failed {
            anyhow::bail!("the last save of the document failed; it is tried again soon");
        }
        let result = self.save_document();
        self.last_save = match &result {
            Ok(()) => LastSave::Worked,
            Err(error) => {
                error!("Could not save the shared document: {error:#}");
                LastSave::Failed
            }
        };
        result
    }

    fn retry_save(&mut self) -> Result<()> {
        if !self.persist {
            return Ok(());
        }
        if self.last_save == LastSave::Failed {
            self.last_save = LastSave::None;
            self.persist()?;
            // Peers were sent nothing while saving failed.
            let _ = self.doc_changed_ping_tx.send(());
        }
        self.persist()
    }

    fn save_document(&mut self) -> Result<()> {
        #[cfg(test)]
        if let Some(left) = &mut self.persist_successes_left {
            if *left == 0 {
                anyhow::bail!("injected persist failure");
            }
            *left -= 1;
        }
        if !self.record_unrecorded() {
            anyhow::bail!("a pending write could not be recorded, so the document is not saved");
        }
        let persistence_file = self.app_config.base_dir.join(".teamtypev/doc");
        let timer = perf::timer("persist");
        let (result, saved_bytes, full) = if self.last_save == LastSave::Worked {
            debug!("Persisting CRDT document incrementally.");
            // Moves Automerge's incremental cursor even when writing fails.
            let bytes = self.crdt_doc.save_incremental();
            (
                if bytes.is_empty() {
                    Ok(())
                } else {
                    sandbox::append_file(&self.app_config.base_dir, &persistence_file, &bytes)
                },
                bytes.len() as u64,
                0,
            )
        } else {
            debug!("Persisting CRDT document fully.");
            let bytes = self.crdt_doc.save();
            // Atomic: a crash while rewriting must not leave a truncated document.
            (
                sandbox::replace_file(&self.app_config.base_dir, &persistence_file, &bytes)
                    .map(|_| ()),
                bytes.len() as u64,
                1,
            )
        };
        timer.done(&[("bytes", saved_bytes), ("full", full)]);
        if result.is_err() {
            // The directory may be gone, and with it the copy of the pending records, which must
            // be on disk before the next save of the document.
            self.pending.borrow_mut().saved(false);
        }
        if result.is_ok() {
            // The document now holds what the displaced files held.
            #[cfg(test)]
            if self.kill_before_displaced_cleanup.is_some() {
                return Ok(());
            }
            for kept in std::mem::take(&mut self.displaced_unsaved) {
                sandbox::remove_displaced(&self.app_config.base_dir, &kept);
                if let Some(token) = kept.file_name().and_then(|name| name.to_str()) {
                    self.crdt_doc.remove_file(&merged_marker(token));
                }
            }
        }
        result.with_context(|| format!("Failed to persist to '{}'", persistence_file.display()))
    }

    fn pending_list(&self) -> PathBuf {
        self.app_config.base_dir.join(".teamtypev/pending-writes")
    }

    /// Records the files the shared document changed but the disk may not yet reflect, with the
    /// bytes the disk had when the document last agreed with it (`None`: no such file). Saved
    /// before any later save of the document, so that a crash never leaves the document ahead of
    /// the disk without this record: restarting would otherwise read the stale files as outside
    /// edits that undo peers' changes, or recreate files peers deleted. The kept bytes are the
    /// base for merging whatever changed on disk meanwhile (for example by a Git command).
    fn mark_pending(&self, paths: impl IntoIterator<Item = RelativePath>) {
        if !self.persist {
            return;
        }
        let mut pending = self.pending.borrow_mut();
        let mut added = false;
        for path in paths {
            let base = || self.disk_content.get(&path).cloned();
            added |= pending.mark(path.clone(), base);
        }
        if added {
            self.save_pending(&mut pending);
        }
    }

    /// Makes the pending record's base the bytes the disk now holds (creating the record if needed).
    fn rebase_pending(&self, path: &RelativePath, base: &[u8]) {
        if !self.persist {
            return;
        }
        let mut pending = self.pending.borrow_mut();
        pending.rebase(path.clone(), Some(base.to_vec()));
        self.save_pending(&mut pending);
    }

    /// While a write is pending, saves the disk bytes just merged into the document together with
    /// the merge, so that after a kill the same bytes are not merged in a second time.
    fn record_merged_base(&mut self, path: &RelativePath, bytes: &[u8]) {
        if self.persist && self.pending.borrow().contains(path) {
            self.crdt_doc.set_file(
                document::Content::Bytes(bytes.to_vec()),
                &self.base_marker(path),
            );
        }
    }

    fn base_marker(&self, path: &RelativePath) -> RelativePath {
        let owner = self
            .marker_owner
            .get_or_init(|| load_marker_owner(&self.app_config.base_dir));
        base_marker(owner, path)
    }

    fn merged_base(&self, path: &RelativePath) -> Option<Vec<u8>> {
        match self.current_file_content(&self.base_marker(path))? {
            document::Content::String(text) => Some(text.as_bytes().to_vec()),
            document::Content::Bytes(bytes) => Some(bytes.clone()),
        }
    }

    fn unmark_pending_many(&self, paths: &[RelativePath]) {
        if !self.persist || paths.is_empty() {
            return;
        }
        let timer = perf::timer("pending.unmark_many");
        let mut pending = self.pending.borrow_mut();
        let mut removed = false;
        for path in paths {
            removed |= pending.unmark(path);
        }
        if removed {
            self.save_pending(&mut pending);
        }
        timer.done(&[("files", paths.len() as u64)]);
    }

    fn unmark_pending(&self, path: &RelativePath) {
        self.unmark_pending_many(std::slice::from_ref(path));
    }

    fn read_pending(&self) -> HashMap<RelativePath, Option<Vec<u8>>> {
        self.pending.borrow().list().clone()
    }

    /// The records as the last run left them on disk.
    fn load_pending(&self) -> HashMap<RelativePath, Option<Vec<u8>>> {
        sandbox::read_file(&self.app_config.base_dir, &self.pending_list())
            .ok()
            .and_then(|bytes| postcard::from_bytes::<Vec<(String, Option<Vec<u8>>)>>(&bytes).ok())
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(path, base)| Some((RelativePath::try_new(&path).ok()?, base)))
            .collect()
    }

    /// Writes the records to disk. A failure is remembered: `persist` retries, and saves nothing
    /// until the disk has the records.
    fn save_pending(&self, pending: &mut PendingWrites) {
        let entries: Vec<(String, Option<Vec<u8>>)> = pending
            .list()
            .iter()
            .map(|(path, base)| (path.display().to_string(), base.clone()))
            .collect();
        let result = postcard::to_allocvec(&entries)
            .map_err(anyhow::Error::from)
            .and_then(|bytes| {
                sandbox::replace_file(&self.app_config.base_dir, &self.pending_list(), &bytes)
            });
        if let Err(error) = &result {
            error!("Could not record pending file writes: {error:#}");
        }
        pending.saved(result.is_ok());
    }

    /// Writes the records that could not be written before; whether the disk has them now.
    fn record_unrecorded(&self) -> bool {
        let mut pending = self.pending.borrow_mut();
        if pending.unsaved() {
            self.save_pending(&mut pending);
        }
        pending.may_save_document()
    }

    /// After a restart, brings files the document is ahead on up to date, before the scan could
    /// mistake them for outside edits. Whatever changed on disk since is merged with the
    /// document first, with the recorded bytes as the base: also for files that were open in an
    /// editor, where dropping the record would delete the peers' changes the document holds and
    /// the disk lacks.
    fn apply_pending_writes(&mut self) {
        for (path, base) in self.read_pending() {
            if git_forward::excluded(&path) {
                self.unmark_pending(&path);
                continue;
            }
            let absolute = self.absolute_path_for_file_path(&path);
            let on_disk = sandbox::read_file(&self.app_config.base_dir, &absolute).ok();
            let doc = self
                .current_file_content(&path)
                .map(|content| match content {
                    document::Content::String(text) => text.as_bytes(),
                    document::Content::Bytes(shared) => shared.as_slice(),
                });
            let in_document = doc.is_some();
            match pending_recovery(on_disk.as_deref(), doc, base.as_deref()) {
                PendingRecovery::Finished => {
                    // The write finished; only clearing the record was interrupted. Merging
                    // would apply the document's own change to itself a second time.
                    if let Some(bytes) = on_disk {
                        self.disk_content.insert(path.clone(), bytes);
                    }
                    self.unmark_pending(&path);
                    self.crdt_doc.remove_file(&self.base_marker(&path));
                    continue;
                }
                PendingRecovery::MergeThenWrite => {
                    // A file that had no base was created by the peer; Git may have made one too.
                    // A saved merge base is newer than the record's: the document already has
                    // everything up to it.
                    let mut base = self.merged_base(&path).or(base);
                    if let Some(bytes) = on_disk {
                        if let Some(document::Content::String(shared)) =
                            self.current_file_content(&path)
                            && was_written(base.as_deref(), shared, &bytes)
                        {
                            base = Some(shared.as_bytes().to_vec());
                        }
                        self.disk_content
                            .insert(path.clone(), base.unwrap_or_default());
                        self.merge_disk_content(&path, bytes);
                    }
                }
                PendingRecovery::KeepOutsideEdit => {
                    // Changed on disk while peers deleted it: the edit wins and is shared again.
                    self.unmark_pending(&path);
                    continue;
                }
                PendingRecovery::Write => {}
            }
            if in_document {
                if let Err(error) = self.try_write_file(&path) {
                    warn!("Could not finish a write interrupted by a restart: {error:#}");
                }
            } else {
                self.remove_disk_file(&path);
            }
        }
    }

    fn open_files_list(&self) -> PathBuf {
        self.app_config.base_dir.join(".teamtypev/open-files")
    }

    fn save_files_open_in_editors(&self) {
        let lines: Vec<String> = self
            .files_open_in_editors
            .iter()
            .map(|file_path| format!("{}\n", file_path.display()))
            .collect();
        let lines = lines.concat();
        sandbox::write_file(
            &self.app_config.base_dir,
            &self.open_files_list(),
            lines.as_bytes(),
        )
        .unwrap_or_else(|err| error!("Failed to save the list of open files: {err}"));
    }

    /// Drops closed files from the recovery list.
    fn release_files(&mut self) {
        let files: Vec<RelativePath> = self.files_open_in_editors.iter().cloned().collect();
        let mut changed = false;
        for file_path in &files {
            self.write_file(file_path);
            if self.owns(file_path) {
                self.files_open_in_editors.remove(file_path);
                changed = true;
            }
        }
        if changed {
            self.save_files_open_in_editors();
        }
    }

    /// Refuses recovery when files left open after a crash differ from persisted history.
    /// Never writes shared text over disk saves; differing versions require manual reconciliation.
    /// After a crash, files that were open in editors may hold saves newer than the persisted
    /// history. Never restore them from history: the disk version is kept, and the scan that
    /// follows shares it like any other edit made while teamtypev was down.
    fn check_files_left_open(&self) {
        let bytes = match sandbox::read_file(&self.app_config.base_dir, &self.open_files_list()) {
            Ok(bytes) => bytes,
            Err(err) if sandbox::is_not_found(&err) => return,
            Err(err) => {
                warn!("Cannot read the list of files open before the last stop: {err}");
                self.save_files_open_in_editors();
                return;
            }
        };
        for line in String::from_utf8_lossy(&bytes).lines() {
            let Ok(path) = RelativePath::try_new(line) else {
                continue;
            };
            let Some(content) = self.current_file_content(&path) else {
                continue;
            };
            let shared = match content {
                document::Content::String(text) => text.as_bytes(),
                document::Content::Bytes(bytes) => bytes.as_slice(),
            };
            let saved = sandbox::read_file(
                &self.app_config.base_dir,
                &self.absolute_path_for_file_path(&path),
            );
            if !saved.is_ok_and(|saved| saved == shared) {
                warn!(
                    "{line} was open in an editor when teamtypev last stopped and differs from \
                     teamtypev's history; keeping the version on disk."
                );
            }
        }
        self.save_files_open_in_editors();
    }

    fn absolute_path_for_file_path(&self, file_path: &RelativePath) -> AbsolutePath {
        AbsolutePath::from_parts(&self.app_config.base_dir, file_path)
            .expect("base_dir should be absolute")
    }

    // Returns the messages to send back to the editor which made the request.
    fn react_to_message_from_editor(
        &mut self,
        editor_id: EditorId,
        message: &EditorProtocolMessageFromEditor,
    ) -> Result<Vec<EditorProtocolMessageToEditor>, EditorProtocolMessageError> {
        if matches!(
            message,
            EditorProtocolMessageFromEditor::DaemonWriter { .. }
        ) {
            return Ok(vec![]);
        }
        if let EditorProtocolMessageFromEditor::Save { uri } = message {
            let path = FileUri::try_from(uri.clone())
                .and_then(|uri| {
                    RelativePath::try_from_absolute(
                        &self.app_config.base_dir,
                        &uri.to_absolute_path(),
                    )
                })
                .map_err(|error| EditorProtocolMessageError {
                    code: -1,
                    message: error.to_string(),
                    data: None,
                })?;
            if !self
                .editor_connections
                .get(&editor_id)
                .is_some_and(|connection| connection.owns(&path))
            {
                return Err(EditorProtocolMessageError {
                    code: -1,
                    message: "File is not shared by this editor".into(),
                    data: None,
                });
            }
            self.file_created_or_changed(&path);
            if !matches!(
                self.current_file_content(&path),
                Some(document::Content::String(_))
            ) {
                return Err(EditorProtocolMessageError {
                    code: -1,
                    message: "The shared file is no longer UTF-8 text; reopen it before saving"
                        .into(),
                    data: None,
                });
            }
            let saved = self.try_write_file(&path);
            self.send_disk_edits();
            saved.map_err(|error| could_not_save(&error))?;
            return Ok(vec![]);
        }
        if let EditorProtocolMessageFromEditor::Open { uri, .. }
        | EditorProtocolMessageFromEditor::Edit { uri, .. } = message
            && let Ok(uri) = FileUri::try_from(uri.clone())
            && let Ok(path) =
                RelativePath::try_from_absolute(&self.app_config.base_dir, &uri.to_absolute_path())
            && self.disk_content.contains_key(&path)
        {
            self.file_created_or_changed(&path);
            if matches!(message, EditorProtocolMessageFromEditor::Edit { .. })
                && !matches!(
                    self.current_file_content(&path),
                    Some(document::Content::String(_))
                )
            {
                return Err(EditorProtocolMessageError {
                    code: -1,
                    message: "The shared file is no longer UTF-8 text; reopen it before editing"
                        .into(),
                    data: None,
                });
            }
        }
        self.send_disk_edits();
        // Proof assumption: an editor's message sees every document change already broadcast.
        debug_assert_eq!(self.disk_edits.len(), 0);
        self.check_edit_name(editor_id, message)?;
        // First, convert the editor message into a component message (+ transformed edits from the
        // OT server).
        let (inside_message, mut messages_to_editor) = self
            .editor_connections
            .get_mut(&editor_id)
            .expect("Could not get editor connection")
            .message_from_editor(!self.git_running, message)?;
        self.record_edit_name(editor_id, message);

        // Then, forward them to the "core", and get back component messages that should be
        // returned to the editor (because, for example, it opened a file with a not up-to-date
        // content.)
        let component_messages_to_editor =
            self.process_component_message(Some(editor_id), &inside_message);

        // And finally, send these component messages back to the editor connection (pass them
        // through the OT server), to retrieve raw messages for the editor.
        let mut more_messages_to_editor =
            self.process_in_editor(editor_id, component_messages_to_editor);

        messages_to_editor.append(&mut more_messages_to_editor);

        Ok(messages_to_editor)
    }

    fn path_of_uri(&self, uri: &str) -> Option<RelativePath> {
        let uri = FileUri::try_from(uri.to_owned()).ok()?;
        RelativePath::try_from_absolute(&self.app_config.base_dir, &uri.to_absolute_path()).ok()
    }

    /// Refuses an edit that is not the next one of its session, and an `open` whose session was
    /// asked about already. Neither changes anything.
    fn check_edit_name(
        &mut self,
        editor_id: EditorId,
        message: &EditorProtocolMessageFromEditor,
    ) -> Result<(), EditorProtocolMessageError> {
        let fits = match message {
            EditorProtocolMessageFromEditor::Open {
                session: Some(session),
                ..
            } => self.named_edits.may_open(session),
            EditorProtocolMessageFromEditor::Edit {
                uri, session, n, ..
            } => match (session, n, self.path_of_uri(uri)) {
                (None, None, _) => true,
                (Some(session), Some(n), Some(path)) => {
                    let fits = self.named_edits.may_edit(session, *n, &path, editor_id);
                    if !fits && let Some(connection) = self.editor_connections.get_mut(&editor_id) {
                        // As after any refused edit, the editor has to open the file again.
                        connection.invalidate_file(&path);
                    }
                    fits
                }
                _ => false,
            },
            _ => true,
        };
        if fits {
            return Ok(());
        }
        Err(EditorProtocolMessageError {
            code: -1,
            message: "This is not the next message of its session; open the file again".into(),
            data: None,
        })
    }

    fn record_edit_name(&mut self, editor_id: EditorId, message: &EditorProtocolMessageFromEditor) {
        match message {
            EditorProtocolMessageFromEditor::Open {
                uri,
                session: Some(session),
                ..
            } => {
                if let Some(path) = self.path_of_uri(uri) {
                    self.named_edits.opened(session, path, editor_id);
                }
            }
            EditorProtocolMessageFromEditor::Edit {
                session: Some(session),
                n: Some(n),
                ..
            } => self.named_edits.edited(session, *n),
            EditorProtocolMessageFromEditor::Close { uri } => {
                if let Some(path) = self.path_of_uri(uri) {
                    self.named_edits.closed(&path, editor_id);
                }
            }
            _ => {}
        }
    }

    /// The answer waits for the save that holds the edits it tells of, as all in the outbox do.
    fn answer_applied(&mut self, editor_id: EditorId, id: JSONRPCId, uri: &str, session: &str) {
        let response = match self.path_of_uri(uri) {
            Some(path) => JSONRPCResponse::RequestSuccess {
                id,
                result: serde_json::json!({
                    "n": self.named_edits.applied(session, path, editor_id)
                }),
            },
            None => JSONRPCResponse::RequestError {
                id: Some(id),
                error: EditorProtocolMessageError {
                    code: -1,
                    message: "This file is not in the shared directory".into(),
                    data: None,
                },
            },
        };
        self.editor_outbox(editor_id)
            .put(OutgoingMessage::Response(response));
    }

    #[must_use]
    fn cursor_id(&self, editor_id: EditorId) -> String {
        self.crdt_doc.actor_id() + "-" + editor_id.to_string().as_str()
    }

    fn handle_message_from_editor(&mut self, editor_id: EditorId, message: IncomingMessage) {
        // An editor that was disconnected may have sent more before it noticed. Nothing of that is
        // applied or answered, so VS Code and Neovim send it again when they reconnect; Emacs keeps
        // it in the buffer and tells the user.
        if !self.editor_connections.contains_key(&editor_id) {
            debug!("Ignoring message from removed editor #{editor_id}.");
            return;
        }
        match message {
            IncomingMessage::Request { id, payload } => {
                // A save by the user is a retry too.
                if matches!(payload, EditorProtocolMessageFromEditor::Save { .. })
                    && let Err(error) = self.retry_save()
                {
                    let error = could_not_save(&error);
                    self.editor_outbox(editor_id)
                        .put_at_once(OutgoingMessage::Response(JSONRPCResponse::RequestError {
                            id: Some(id),
                            error,
                        }));
                    return;
                }
                if let EditorProtocolMessageFromEditor::Applied { uri, session } = &payload {
                    self.answer_applied(editor_id, id, uri, session);
                    return;
                }
                let result = self.react_to_message_from_editor(editor_id, &payload);
                match result {
                    Err(error) => {
                        error!("Error for JSON-RPC request: {:?}", error);
                        // A rejected edit makes this editor's connection forget the file, so the
                        // daemon owns it again and must write what it was holding back.
                        self.release_files();
                        let id = Some(id);
                        let response =
                            OutgoingMessage::Response(JSONRPCResponse::RequestError { id, error });
                        let outbox = self.editor_outbox(editor_id);
                        // Any other refusal makes an editor open the file again from the last
                        // text that was confirmed to it, and send later edits again. It must have
                        // the answers to those that the document has.
                        if matches!(payload, EditorProtocolMessageFromEditor::Open { .. }) {
                            outbox.put_at_once(response);
                        } else {
                            outbox.put(response);
                        }
                    }
                    Ok(messages) => {
                        let names_edits = matches!(
                            payload,
                            EditorProtocolMessageFromEditor::DaemonWriter { named_edits: true }
                        );
                        let result = if names_edits {
                            serde_json::json!({ "namedEdits": 1 })
                        } else {
                            "success".into()
                        };
                        let response = OutgoingMessage::Response(JSONRPCResponse::RequestSuccess {
                            id,
                            result,
                        });
                        let outbox = self.editor_outbox(editor_id);
                        if matches!(
                            payload,
                            EditorProtocolMessageFromEditor::DaemonWriter { .. }
                        ) {
                            outbox.put_at_once(response);
                        } else {
                            outbox.put(response);
                        }
                        for message in messages {
                            outbox.put(OutgoingMessage::Notification(message));
                        }
                    }
                }
            }
            IncomingMessage::Notification { payload } => {
                // A question without an `id` cannot be answered.
                if matches!(payload, EditorProtocolMessageFromEditor::Applied { .. }) {
                    return;
                }
                let _ = self.react_to_message_from_editor(editor_id, &payload);
            }
        }
    }

    fn handle_watcher_event(&mut self, watcher_event: &WatcherEvent) {
        if self.git_running {
            return;
        }
        let Ok(relative_file_path) =
            RelativePath::try_from_path(&self.app_config.base_dir, &watcher_event.file_path)
        else {
            debug!(
                "Ignoring watcher event for '{}', which is not a path in the shared directory.",
                watcher_event.file_path.display()
            );
            return;
        };

        if git_forward::excluded(&relative_file_path) {
            return;
        }
        {
            match watcher_event.event_type {
                WatcherEventType::Created | WatcherEventType::Changed => {
                    self.file_created_or_changed(&relative_file_path);
                    if matches!(
                        self.current_file_content(&relative_file_path),
                        Some(document::Content::String(_))
                    ) {
                        self.write_file(&relative_file_path);
                    }
                }
                // Handled where the events arrive (`spawn_file_watcher`): a rescan follows.
                WatcherEventType::Lost => {}
                WatcherEventType::Removed => {
                    let absolute = self.absolute_path_for_file_path(&relative_file_path);
                    if sandbox::exists(&self.app_config.base_dir, &absolute).unwrap_or(false) {
                        self.file_created_or_changed(&relative_file_path);
                    } else {
                        self.file_removed(&relative_file_path);
                        // With an editor open, the deletion is merged as an outside edit to
                        // empty text; text that survives it (a concurrent peer's) belongs on disk.
                        if matches!(
                            self.current_file_content(&relative_file_path),
                            Some(document::Content::String(text)) if !text.is_empty()
                        ) {
                            self.write_file(&relative_file_path);
                        }
                    }
                }
            }
        }
    }

    fn file_removed(&mut self, relative_file_path: &RelativePath) {
        if self.deferred_writes.contains(relative_file_path)
            && !self.disk_content.contains_key(relative_file_path)
        {
            // A write is pending and the daemon never put this file on disk, so its absence is
            // not a deletion by the user (same rule as the rescan in `read_current_content_from_dir`).
            return;
        }
        self.remove_file(relative_file_path);
        let _ = self.doc_changed_ping_tx.send(());
    }

    /// Whether this daemon, which is not the sharer, starts a join of a directory that has not
    /// joined before, or goes on with one that was stopped before it got the sharer's files. A
    /// document without a sharer's history (none saved, or the saved one unreadable) has not
    /// joined.
    fn starts_or_continues_first_join(&self) -> bool {
        let base_dir = &self.app_config.base_dir;
        let marker = base_dir.join(JOINING_MARKER);
        let has_history = self
            .current_file_content(&RelativePath::new(HISTORY_ID))
            .is_some();
        if has_history && !sandbox::exists(base_dir, &marker).unwrap_or(false) {
            return false;
        }
        if self.persist
            && let Err(error) = sandbox::write_file(base_dir, &marker, b"")
        {
            warn!("Could not note that this directory is joining: {error:#}");
        }
        true
    }

    /// Before a join writes the sharer's files: a file here whose content differs from the
    /// shared file of the same name moves next to it, under the name of a conflict copy. The
    /// shared file then takes its place like in an empty directory, so neither text is merged
    /// into the other or written over it, and the copy is shared like any file of the directory
    /// once the join is complete. A file that cannot be moved is merged instead, as a file
    /// created outside while the daemon runs is, and the daemon says so.
    fn set_aside_differing_files(&self) {
        let base_dir = self.app_config.base_dir.clone();
        for path in self.crdt_doc.files() {
            if self.disk_content.contains_key(&path)
                || git_forward::excluded(&path)
                || !self.owns(&path)
            {
                continue;
            }
            let Ok(absolute) = AbsolutePath::from_parts(&base_dir, &path) else {
                continue;
            };
            let Ok(local) = sandbox::read_file(&base_dir, &absolute) else {
                continue;
            };
            let shared = match self.current_file_content(&path) {
                Some(document::Content::String(text)) => text.as_bytes(),
                Some(document::Content::Bytes(bytes)) => bytes.as_slice(),
                None => continue,
            };
            // An empty file holds nothing to keep.
            if local.is_empty() || local == shared {
                continue;
            }
            let free = (1..=1000u64).find_map(|counter| {
                let copy = self.crdt_doc.conflict_copy(&path, counter);
                let absolute_copy = AbsolutePath::from_parts(&base_dir, &copy).ok()?;
                let taken = self.crdt_doc.file_exists(&copy)
                    || sandbox::exists(&base_dir, &absolute_copy).unwrap_or(true);
                (!taken).then_some((copy, absolute_copy))
            });
            let Some((copy, absolute_copy)) = free else {
                warn!(
                    "Your {path} differs from the shared one and no name is free for a copy of it, so the two are merged."
                );
                continue;
            };
            match sandbox::rename_file(&base_dir, &absolute, &absolute_copy) {
                Ok(()) => info!(
                    "Your {path} differs from the shared one, which takes its place. Yours is kept as {copy}."
                ),
                Err(error) => warn!(
                    "Your {path} differs from the shared one and could not be kept as {copy}, so the two are merged: {error:#}"
                ),
            }
        }
    }

    /// Ends the first join once this document holds a sharer's history and everything the peer
    /// had when it last wrote: from then on the files of the directory are shared.
    fn finish_joining_if_caught_up(&mut self, peer_state: &SyncState) {
        let caught_up = self
            .current_file_content(&RelativePath::new(HISTORY_ID))
            .is_some()
            && peer_state
                .their_heads
                .as_ref()
                .is_some_and(|heads| self.crdt_doc.has_changes(heads));
        if !caught_up {
            return;
        }
        self.joining = false;
        // The marker goes only once the saved document holds the sharer's files. If it stays, a
        // restart waits for the sharer again before it shares the files here.
        if self.persist && self.persist().is_ok() {
            let base_dir = &self.app_config.base_dir;
            if let Err(error) = sandbox::remove_file(base_dir, &base_dir.join(JOINING_MARKER)) {
                debug!("Could not remove the note that this directory is joining: {error:#}");
            }
        }
        self.read_current_content_from_dir(false);
    }

    // We react to file creations and changes in the same way because macOS sometimes
    // registers a creation when the file is only changed. We check whether or not the CRDT
    // contains the file already in the `update_text` method anyway.
    fn file_created_or_changed(&mut self, relative_file_path: &RelativePath) {
        if self.git_running
            || (self.deferred_removals.contains(relative_file_path)
                && !self.crdt_doc.file_exists(relative_file_path))
            || (self.joining && !self.crdt_doc.file_exists(relative_file_path))
        {
            return;
        }
        let file_path = self.absolute_path_for_file_path(relative_file_path);
        let new_content = match sandbox::read_file(&self.app_config.base_dir, &file_path) {
            Ok(content) => content,
            Err(e) => {
                if sandbox::is_not_found(&e) {
                    self.file_removed(relative_file_path);
                    return;
                }
                warn!(
                    "The file watcher noticed a file creation/change for {relative_file_path}, \
                    but we couldn't read it: {e} (probably it was deleted after the change?)"
                );
                return;
            }
        };
        self.merge_disk_content(relative_file_path, new_content);
    }

    fn merge_disk_content(&mut self, relative_file_path: &RelativePath, new_content: Vec<u8>) {
        let record = self.disk_content.get(relative_file_path).map(Vec::as_slice);
        let record_text = record.and_then(|bytes| std::str::from_utf8(bytes).ok());
        let shared_text = match self.current_file_content(relative_file_path) {
            Some(document::Content::String(current)) => Some(current.as_bytes()),
            _ => None,
        };
        // Without a record of the disk, while running, the file is new: it and the shared text
        // were made from nothing separately (a peer created the same file), and both are kept.
        let plan = merge_plan(
            record,
            record_text.is_some(),
            &new_content,
            std::str::from_utf8(&new_content).is_ok(),
            shared_text,
            self.started,
        );
        let base_text = match plan {
            MergePlan::Unchanged => return,
            MergePlan::ThreeWay(Base::Record) => record_text,
            _ => Some(""),
        };
        if merge_marks_pending(plan, self.started) {
            // (Not during startup, when no file has a record yet: that would record "no file".)
            // The merge changes the document before anything is saved. Recorded after it, the
            // base of the pending write would be the new disk bytes, and a crash then made the
            // restart take the file for finished and write the saved, older text over the edit.
            self.mark_pending([relative_file_path.clone()]);
        }
        if let Ok(new_content) = String::from_utf8(new_content.clone()) {
            if plan == MergePlan::AdoptShared {
                // The outside write is exactly the shared text (for example Git applied the same
                // change a peer made). Merging it would apply that change a second time.
                self.disk_content
                    .insert(relative_file_path.clone(), new_content.into_bytes());
                return;
            }
            let desired = if let MergePlan::ThreeWay(_) = plan {
                let (Some(base), Some(document::Content::String(current))) =
                    (base_text, self.current_file_content(relative_file_path))
                else {
                    unreachable!("a three-way merge needs a text record and shared text")
                };
                let shared: operational_transform::OperationSeq =
                    TextDelta::from(crate::types::checked_diff(base, current)).into();
                let outside: operational_transform::OperationSeq =
                    TextDelta::from(crate::types::checked_diff(base, &new_content)).into();
                let (_, outside) = shared
                    .transform(&outside)
                    .expect("Disk and shared edits have the same base");
                TextDelta::from(outside)
                    .apply_to(current)
                    .expect("Transformed disk edit fits shared text")
            } else {
                new_content.clone()
            };
            self.record_merged_base(relative_file_path, new_content.as_bytes());
            self.disk_content
                .insert(relative_file_path.clone(), new_content.into_bytes());
            self.keep_text_before_loss(relative_file_path, |text| {
                trash::mostly_replaced(text, &desired)
            });
            if let Some(delta) = self.crdt_doc.update_text(&desired, relative_file_path) {
                self.disk_edits.push(ComponentMessage::Edit {
                    file_path: relative_file_path.clone(),
                    delta,
                });
            }
        } else {
            self.invalidate_editor_file(relative_file_path);
            self.record_merged_base(relative_file_path, &new_content);
            self.disk_content
                .insert(relative_file_path.clone(), new_content.clone());
            self.crdt_doc
                .set_file(document::Content::Bytes(new_content), relative_file_path);
        }
        let _ = self.doc_changed_ping_tx.send(());
    }

    /// Binary replacements invalidate text operations until the editor reopens the file.
    fn invalidate_editor_file(&mut self, path: &RelativePath) {
        for connection in self.editor_connections.values_mut() {
            connection.invalidate_file(path);
        }
    }

    fn send_disk_edits(&mut self) {
        for message in std::mem::take(&mut self.disk_edits) {
            self.broadcast_to_editors(None, &message);
        }
    }

    /// A sync message the document refuses is logged and has no effect; it must not crash us.
    #[must_use]
    fn apply_sync_message_to_doc(
        &mut self,
        message: AutomergeSyncMessage,
        peer_state: &mut SyncState,
    ) -> Vec<Patch> {
        match self
            .crdt_doc
            .try_receive_sync_message_log_patches(message, peer_state)
        {
            Ok(patches) => {
                let _ = self.doc_changed_ping_tx.send(());
                patches
            }
            Err(error) => {
                error!("Ignoring a sync message that the document refuses: {error:#}");
                vec![]
            }
        }
    }

    #[must_use]
    fn get_heads(&mut self) -> Vec<ChangeHash> {
        self.crdt_doc.get_heads()
    }

    #[must_use]
    fn random_delta(&self) -> TextDelta {
        let Some(document::Content::String(text)) =
            self.current_file_content(&RelativePath::new(TEST_FILE_PATH))
        else {
            panic!("Should have initialized text before performing random edit");
        };
        let mut rng = rand::rng();
        let options = ["d", "ü", "🥕", "💚", "\n"];
        let random_text: String = repeat_with(|| options[rng.random_range(0..options.len())])
            .take(4)
            .collect();
        let text_length = text.chars().count();
        let random_position = rng.random_range(0..=text_length);

        let mut delta = TextDelta::default();
        delta.retain(random_position);
        delta.insert(&random_text);

        // TODO: Delete the end/beginning of the content on purpose sometimes!
        // Goal is to make "more critical" edits more likely. Like an "inverted" gauss curve :D
        let mut deletion_length = 0;
        if (text_length - random_position) > 0 {
            deletion_length = rng.random_range(0..(text_length - random_position));
            deletion_length = deletion_length.min(3);
        }
        delta.delete(deletion_length);

        delta
    }

    fn put_for_editor(&mut self, editor_id: EditorId, message: OutgoingMessage) {
        if self.editor_connections.contains_key(&editor_id) {
            self.editor_outbox(editor_id).put(message);
        }
    }

    fn editor_outbox(&mut self, editor_id: EditorId) -> &mut EditorOutbox {
        self.editor_outboxes
            .get_mut(&editor_id)
            .expect("a connected editor has an outbox")
    }

    fn write_files_changed_in_file_deltas(
        &mut self,
        file_deltas: &[FileTextDelta],
        also_write: HashSet<RelativePath>,
    ) {
        // Collect file paths into a set, so we don't write files multiple times on complex
        // patches.
        let mut file_paths = also_write;
        for FileTextDelta { file_path, .. } in file_deltas {
            file_paths.insert(file_path.clone());
        }

        self.write_files_batched(file_paths);
    }

    /// Writes each file, clearing the pending-write records once at the end. Clearing a record
    /// rewrites the whole list, so doing it per file made a join of many files quadratic. A kill
    /// before the clearing leaves records of files that are already written, which a restart
    /// recognizes as finished.
    fn write_files_batched(&mut self, file_paths: impl IntoIterator<Item = RelativePath>) {
        self.unmark_batch = Some(vec![]);
        for file_path in file_paths {
            self.write_file(&file_path);
        }
        if let Some(done) = self.unmark_batch.take() {
            self.unmark_pending_many(&done);
            // After the records: a save between the writes must not hold a record without the
            // marker that corrects its base.
            for file_path in &done {
                self.crdt_doc.remove_file(&self.base_marker(file_path));
            }
        }
    }

    // 🧑 "make it work for three or more people reliably"
    // 🧑 "their save just tells teamtype to write"
    /// Merges outside changes before writing shared text.
    fn write_file(&mut self, file_path: &RelativePath) {
        if self.git_running {
            self.mark_pending([file_path.clone()]);
            self.deferred_writes.insert(file_path.clone());
            return;
        }
        if let Err(error) = self.try_write_file(file_path) {
            if error.is::<DocumentNotSaved>() {
                error!("Shared file {file_path}: {error:#}");
            } else {
                error!("Could not write shared file {file_path}: {error:#}");
            }
        }
    }

    fn try_write_file(&mut self, file_path: &RelativePath) -> Result<()> {
        if self.git_running {
            self.mark_pending([file_path.clone()]);
            self.deferred_writes.insert(file_path.clone());
            anyhow::bail!("Git is running; retry saving when the command finishes");
        }
        let timer = perf::timer("file.write");
        let result = self.write_file_now(file_path);
        timer.done(&[("failed", u64::from(result.is_err()))]);
        if result.is_err() {
            // Keep the shared file: a rescan must not read it as deleted on disk, and the next
            // rescan (any watcher event) writes it again.
            self.deferred_writes.insert(file_path.clone());
        }
        result
    }

    fn write_file_now(&mut self, file_path: &RelativePath) -> Result<()> {
        // The document is saved before the file is replaced, and a crash in between leaves the
        // document ahead of the file: the record lets the restart finish the write instead of
        // reading the old file as an outside edit that undoes the change.
        self.mark_pending([file_path.clone()]);
        if self.disk_content.contains_key(file_path) {
            self.file_created_or_changed(file_path);
        }
        while let Some(content) = self.current_file_content(file_path).cloned() {
            let bytes = match &content {
                document::Content::String(text) => text.as_bytes(),
                document::Content::Bytes(bytes) => bytes,
            };
            let timer = perf::timer("file.write.ensure");
            let ensured = self.ensure_file_has_bytes(file_path, bytes);
            timer.done(&[("bytes", bytes.len() as u64)]);
            ensured?;
            if self.current_file_content(file_path) == Some(&content) {
                break;
            }
        }
        let timer = perf::timer("file.write.unmark");
        if let Some(batch) = &mut self.unmark_batch {
            batch.push(file_path.clone());
        } else {
            self.unmark_pending(file_path);
            self.crdt_doc.remove_file(&self.base_marker(file_path));
        }
        timer.done(&[]);
        Ok(())
    }

    fn ensure_file_has_bytes(&mut self, file_path: &RelativePath, bytes: &[u8]) -> Result<()> {
        if git_forward::excluded(file_path) {
            return Ok(());
        }
        let abs_path = AbsolutePath::from_parts(&self.app_config.base_dir, file_path)?;
        if sandbox::exists(&self.app_config.base_dir, &abs_path)
            .context("Failed to check for file existence before writing")?
        {
            if let Ok(current_bytes) = sandbox::read_file(&self.app_config.base_dir, &abs_path) {
                if bytes == current_bytes {
                    debug!("File content is already the desired one, not writing.");
                    // Record what is on disk. A stale record would make the next watcher event
                    // merge this very text as an outside edit, duplicating it.
                    self.disk_content.insert(file_path.clone(), bytes.to_vec());
                    // The record is cleared next; a restart must find the document at least as
                    // new as this file.
                    if self.persist {
                        self.persist().context(DocumentNotSaved)?;
                    }
                    return Ok(());
                }
            } else {
                debug!("Failed to read {abs_path} to check for equal content before writing.");
            }
        } else {
            info!("Creating file {file_path}.");
        }

        if self.persist {
            self.persist().context(DocumentNotSaved)?;
        }
        #[cfg(test)]
        if KILL_BEFORE_SWAP.with(std::cell::Cell::get) {
            anyhow::bail!("injected kill before the swap");
        }
        // The displaced file stays in `.teamtypev` until the document holds its bytes on disk,
        // so a kill right after the swap cannot lose an outside write made since our last read.
        let prefix = self.persist.then(|| displaced_prefix(file_path));
        let (displaced, kept) = sandbox::replace_file_keeping(
            &self.app_config.base_dir,
            &abs_path,
            bytes,
            prefix.as_deref(),
            // Without a record the displaced bytes merge from the empty base (below); stored so,
            // a restart after a kill merges them the same way, not from the base that the pending
            // record has by then (our own bytes).
            Some(self.disk_content.get(file_path).map_or(&[], Vec::as_slice)),
        )
        .with_context(|| format!("Failed to write to file {abs_path}"))?;
        if let Some(displaced) = displaced {
            let record = self.disk_content.get(file_path).map(Vec::as_slice);
            let outside = !same_opt(record, Some(&displaced));
            let action = displaced_action(record, &displaced);
            // Also without a record: a file created outside and not yet seen by the watcher
            // would otherwise be lost, since its watcher event only finds our bytes. An empty
            // file without a record holds nothing to lose (it may be the placeholder that
            // opening a new file creates), and merging it would replace the shared text.
            if action != DisplacedAction::Ignore {
                // Without a record the file did not exist when the daemon last looked, so the
                // outside file and the shared text were both created from nothing: merge them
                // from the empty base instead of letting the outside text replace the shared one.
                self.disk_content.entry(file_path.clone()).or_default();
                self.merge_disk_content(file_path, displaced);
            }
            if outside && self.persist {
                // The disk now holds our bytes, a state older than the document will be after
                // this merge. Until the write catches up, the record's base must be that state,
                // or a restart would read our own bytes as an outside edit and apply it twice.
                self.rebase_pending(file_path, bytes);
                // The saved base must describe the disk as it is now, not the displaced bytes.
                self.record_merged_base(file_path, bytes);
                if let Some(token) = kept
                    .as_ref()
                    .and_then(|kept| kept.file_name())
                    .and_then(|name| name.to_str())
                {
                    self.crdt_doc.set_file(
                        document::Content::String(String::new()),
                        &merged_marker(token),
                    );
                }
                self.displaced_unsaved.extend(kept);
                // The disk holds `bytes` now, whether or not saving works; a stale record would
                // make the watcher event of this write revert the merged outside edit.
                self.disk_content.insert(file_path.clone(), bytes.to_vec());
                self.persist()?;
                return Ok(());
            }
        }
        if let Some(kept) = kept {
            sandbox::remove_displaced(&self.app_config.base_dir, &kept);
        }
        self.disk_content.insert(file_path.clone(), bytes.to_vec());
        Ok(())
    }

    /// A base marker belongs to a pending record (`record_merged_base`). One without a record
    /// is left from a run that died between clearing the record and saving the document
    /// without the marker; kept, it would be the base of the file's next pending write.
    fn drop_base_markers_without_record(&mut self) {
        let owner = self
            .marker_owner
            .get_or_init(|| load_marker_owner(&self.app_config.base_dir));
        let prefix = base_marker_prefix(owner);
        for marker in self.crdt_doc.files() {
            let recorded = pending_core::parse_hex_after(
                prefix.as_bytes(),
                marker.display().to_string().as_bytes(),
            )
            .and_then(|bytes| String::from_utf8(bytes).ok())
            .and_then(|path| RelativePath::try_new(&path).ok())
            .map(|path| self.pending.borrow().contains(&path));
            if recorded == Some(false) {
                self.crdt_doc.remove_file(&marker);
            }
        }
    }

    /// Puts back the files that a removal had taken out of their place when the daemon died
    /// (`sandbox::remove_file_returning`). The pending record of such a file then decides as for
    /// any file: removed again if it holds what the document last agreed with, kept and shared
    /// if another program had written to it.
    fn restore_removed(&self) {
        let base_dir = &self.app_config.base_dir;
        let dir = base_dir.join(".teamtypev");
        for entry in sandbox::list_dir(base_dir, &dir) {
            let Some(name) = entry.file_name().and_then(|name| name.to_str()) else {
                continue;
            };
            let Some(path) =
                parse_kept("removed", name).and_then(|path| RelativePath::try_new(&path).ok())
            else {
                continue;
            };
            let Ok(bytes) = sandbox::read_file(base_dir, &entry) else {
                continue;
            };
            if bytes.is_empty() {
                // The name reserved before the move, or an empty file: nothing to lose.
                let _ = sandbox::remove_file(base_dir, &entry);
                continue;
            }
            let absolute = self.absolute_path_for_file_path(&path);
            if let Err(error) = sandbox::restore_taken(base_dir, &entry, &absolute) {
                let kept = dir.join(format!("lost-{name}"));
                let _ = sandbox::rename_file(base_dir, &entry, &kept);
                warn!(
                    "{path} was being removed when teamtypev last stopped and cannot be put \
                     back ({error:#}); its content is kept at {}",
                    kept.display()
                );
            }
        }
    }

    /// Removes displaced files that hold the bytes the document itself had: a kill before the
    /// swap left the staged new bytes behind. Must run before anything changes the document.
    fn drop_staged_displaced(&self) {
        let dir = self.app_config.base_dir.join(".teamtypev");
        for entry in sandbox::list_dir(&self.app_config.base_dir, &dir) {
            let Some(name) = entry.file_name().and_then(|name| name.to_str()) else {
                continue;
            };
            if Path::new(&name)
                .extension()
                .is_some_and(|ext| ext == "base")
            {
                continue;
            }
            let Some(path) = parse_kept("displaced", name) else {
                continue;
            };
            let shared = RelativePath::try_new(&path)
                .ok()
                .and_then(|path| self.current_file_content(&path))
                .map(|content| match content {
                    document::Content::String(text) => text.as_bytes().to_vec(),
                    document::Content::Bytes(bytes) => bytes.clone(),
                });
            if sandbox::read_file(&self.app_config.base_dir, &entry).ok() == shared {
                sandbox::remove_displaced(&self.app_config.base_dir, &entry);
            }
        }
    }

    /// After a restart, merges outside writes that a kill displaced from a file while the daemon
    /// was replacing it. `pending_before` is the pending record as the previous run left it; its
    /// base is the common ancestor. Without a base the bytes are kept apart, never dropped.
    fn recover_displaced(&mut self, pending_before: &HashMap<RelativePath, Option<Vec<u8>>>) {
        let dir = self.app_config.base_dir.join(".teamtypev");
        for entry in sandbox::list_dir(&self.app_config.base_dir, &dir) {
            let Some(name) = entry.file_name().and_then(|name| name.to_str()) else {
                continue;
            };
            if Path::new(&name)
                .extension()
                .is_some_and(|ext| ext == "base")
            {
                continue;
            }
            let Some(path) = parse_kept("displaced", name) else {
                continue;
            };
            let Ok(path) = RelativePath::try_new(&path) else {
                continue;
            };
            let Ok(bytes) = sandbox::read_file(&self.app_config.base_dir, &entry) else {
                continue;
            };
            let on_disk = sandbox::read_file(
                &self.app_config.base_dir,
                &self.absolute_path_for_file_path(&path),
            )
            .ok();
            let shared = self
                .current_file_content(&path)
                .map(|content| match content {
                    document::Content::String(text) => text.as_bytes().to_vec(),
                    document::Content::Bytes(bytes) => bytes.clone(),
                });
            // The saved document records that this file was merged: only the cleanup is left.
            if self.crdt_doc.file_exists(&merged_marker(name)) {
                sandbox::remove_displaced(&self.app_config.base_dir, &entry);
                self.crdt_doc.remove_file(&merged_marker(name));
                continue;
            }
            // Equal to what we were writing (killed before the swap).
            if shared.as_ref() == Some(&bytes) || on_disk.as_ref() == Some(&bytes) {
                sandbox::remove_displaced(&self.app_config.base_dir, &entry);
                continue;
            }
            // The base is what the daemon had last read from the file; the pending record's base
            // is older and would apply edits the daemon had already merged a second time.
            let stored_base = {
                let mut base = entry.clone().into_os_string();
                base.push(".base");
                sandbox::read_file(&self.app_config.base_dir, Path::new(&base))
                    .ok()
                    .map(Some)
            };
            if let (Some(base), true, Some(on_disk)) = (
                stored_base.as_ref().or_else(|| pending_before.get(&path)),
                shared.is_some(),
                on_disk,
            ) {
                {
                    self.disk_content
                        .insert(path.clone(), base.clone().unwrap_or_default());
                    self.merge_disk_content(&path, bytes);
                    // A kill after the next save and before the write must not read the
                    // disk as newer than the document (no record would make the disk win).
                    self.rebase_pending(&path, &on_disk);
                    self.disk_content.insert(path.clone(), on_disk);
                    self.crdt_doc.set_file(
                        document::Content::String(String::new()),
                        &merged_marker(name),
                    );
                    // Removed once a save of the document includes the merge.
                    self.displaced_unsaved.push(entry.clone());
                    if let Err(error) = self.try_write_file(&path) {
                        warn!("Could not write {path} after merging a displaced edit: {error:#}");
                    }
                }
            } else {
                {
                    let kept = dir.join(format!("lost-{name}"));
                    let _ = sandbox::rename_file(&self.app_config.base_dir, &entry, &kept);
                    warn!(
                        "{path} was replaced while another program changed it; the other \
                         version is kept at {}",
                        kept.display()
                    );
                }
            }
        }
    }

    fn read_current_content_from_dir(&mut self, init: bool) {
        if self.git_running {
            return;
        }
        debug!("Reading current contents from disk (init: {init}).");
        let scan_timer = perf::timer("scan.dir");
        let enumerate_timer = perf::timer("scan.enumerate");
        let mut paths = sandbox::enumerate_non_ignored_files(&self.app_config);
        enumerate_timer.done(&[("files", paths.len() as u64)]);
        paths.extend(
            self.crdt_doc
                .files()
                .iter()
                .filter(|path| !git_forward::excluded(path))
                .map(|path| self.absolute_path_for_file_path(path).to_path_buf()),
        );
        paths.sort();
        paths.dedup();
        let scanned = paths.len() as u64;
        for file_path in paths {
            match sandbox::read_file(&self.app_config.base_dir, &file_path) {
                Ok(bytes) => {
                    let Ok(relative_file_path) =
                        RelativePath::try_from_path(&self.app_config.base_dir, &file_path)
                    else {
                        warn!(
                            "Skipping '{}': not a path in the shared directory.",
                            file_path.display()
                        );
                        continue;
                    };
                    if git_forward::excluded(&relative_file_path) {
                        continue;
                    }
                    if init {
                        self.disk_content
                            .insert(relative_file_path.clone(), bytes.clone());
                        if let Ok(text) = String::from_utf8(bytes.clone()) {
                            self.crdt_doc
                                .set_file(document::Content::String(text), &relative_file_path);
                        } else {
                            self.crdt_doc
                                .set_file(document::Content::Bytes(bytes), &relative_file_path);
                        }
                    } else {
                        self.file_created_or_changed(&relative_file_path);
                    }
                }
                // Deleted, or not written yet: handled below.
                Err(e) if sandbox::is_not_found(&e) => {
                    debug!("No file '{}'.", file_path.display());
                }
                Err(e) => {
                    warn!("Failed to read file '{}': {e}", file_path.display());
                }
            }
        }

        for relative_file_path in self.crdt_doc.files() {
            if self.deferred_writes.contains(&relative_file_path)
                && !self.disk_content.contains_key(&relative_file_path)
            {
                continue;
            }
            let Ok(absolute_file_path) =
                AbsolutePath::from_parts(&self.app_config.base_dir, &relative_file_path)
            else {
                warn!("Skipping unsafe shared file name {relative_file_path}.");
                continue;
            };
            if git_forward::excluded(&relative_file_path) {
                continue;
            }
            if !sandbox::exists(&self.app_config.base_dir, &absolute_file_path).unwrap_or(true) {
                warn!(
                    "File {relative_file_path} exists in the CRDT, but not on disk. Deleting from CRDT."
                );
                self.remove_file(&relative_file_path);
            }
        }
        scan_timer.done(&[("files", scanned), ("init", u64::from(init))]);
        let _ = self.doc_changed_ping_tx.send(());
    }

    /// Reconciles open files before Git reads them.
    fn flush_git_files(&mut self) -> Result<()> {
        let paths: Vec<_> = self.files_open_in_editors.iter().cloned().collect();
        for path in paths {
            if git_forward::excluded(&path) {
                continue;
            }
            self.try_write_file(&path)?;
        }
        Ok(())
    }

    /// Defers shared-file I/O at the same actor boundary that flushes pre-command edits.
    fn start_git(&mut self, heads: &[ChangeHash], defer: bool) -> Result<bool> {
        if self.git_running || !self.crdt_doc.has_changes(heads) {
            return Ok(false);
        }
        self.flush_git_files()?;
        // A command that only reads the files (a diff in a pager can stay open for hours) must
        // not hold back file writes, rescans and other people's commands.
        self.git_running = defer;
        Ok(true)
    }

    /// Merges completed Git writes before writing edits received during the command.
    fn finish_git(&mut self) -> Result<()> {
        if !self.git_running {
            return Ok(());
        }
        self.git_running = false;
        self.retry_removals();
        self.read_current_content_from_dir(false);
        let mut result = Ok(());
        for path in std::mem::take(&mut self.deferred_writes) {
            if let Err(error) = self.try_write_file(&path) {
                result = Err(error);
            }
        }
        self.flush_git_files()?;
        result
    }

    /// The disk bytes, if they differ from what the daemon last saw there.
    fn unhandled_outside_write(&self, file_path: &RelativePath) -> Option<Vec<u8>> {
        let absolute = self.absolute_path_for_file_path(file_path);
        let bytes = sandbox::read_file(&self.app_config.base_dir, &absolute).ok()?;
        (self.disk_content.get(file_path) != Some(&bytes)).then_some(bytes)
    }

    fn remove_disk_file(&mut self, file_path: &RelativePath) {
        // The disk no longer has the file, so it must not be compared against later; otherwise
        // the next write of a recreated file reads the missing file as a local deletion.
        let last_seen = self.disk_content.remove(file_path);
        let absolute = self.absolute_path_for_file_path(file_path);
        let prefix = self.persist.then(|| kept_prefix("removed", file_path));
        match sandbox::remove_file_returning(
            &self.app_config.base_dir,
            &absolute,
            prefix.as_deref(),
        ) {
            Ok((removed, taken))
                if removed_action(last_seen.as_deref(), &removed) == RemovedAction::MergeBack =>
            {
                // An outside write landed between the daemon's last look and the removal: the
                // edit wins, is shared again and the file is written back. The removal is undone
                // first: until the document is saved with the edit, the file is its only copy.
                let restored = taken.as_ref().is_some_and(|taken| {
                    sandbox::restore_taken(&self.app_config.base_dir, taken, &absolute).is_ok()
                });
                self.merge_disk_content(file_path, removed);
                if !restored {
                    // The daemon took the file away itself. With a record of it, the write would
                    // read the missing file as a deletion by the user and drop the edit.
                    self.disk_content.remove(file_path);
                }
                self.write_file(file_path);
                // A record of the disk says the write went through: the copy that could not be
                // put back is then no longer the only one.
                let written = self.disk_content.contains_key(file_path);
                if let Some(taken) = taken.filter(|_| !restored && written) {
                    sandbox::remove_displaced(&self.app_config.base_dir, &taken);
                }
                return;
            }
            Ok((_, taken)) => {
                if let Some(taken) = taken {
                    sandbox::remove_displaced(&self.app_config.base_dir, &taken);
                }
            }
            Err(error) => warn!("Failed to remove file {file_path}: {error}"),
        }
        if matches!(
            sandbox::exists(&self.app_config.base_dir, &absolute),
            Ok(true)
        ) {
            // Retried on the next rescan; until then the leftover file is not an outside file, so
            // keep what was last seen: only a different content is an outside write.
            if let Some(last_seen) = last_seen {
                self.disk_content.insert(file_path.clone(), last_seen);
            }
            self.deferred_removals.insert(file_path.clone());
        } else {
            self.unmark_pending(file_path);
            self.crdt_doc.remove_file(&self.base_marker(file_path));
        }
    }

    fn retry_removals(&mut self) {
        for path in std::mem::take(&mut self.deferred_removals) {
            if self.crdt_doc.file_exists(&path) {
            } else if let Some(bytes) = self.unhandled_outside_write(&path) {
                // Written meanwhile: the edit wins, as for an immediate removal.
                self.merge_disk_content(&path, bytes);
            } else {
                self.remove_disk_file(&path);
            }
        }
    }

    fn current_file_content(&self, file_path: &RelativePath) -> Option<&document::Content> {
        self.crdt_doc.current_file_content(file_path)
    }

    fn file_content_at(&self, file_path: &RelativePath, heads: &[ChangeHash]) -> Result<String> {
        self.crdt_doc.file_content_at(file_path, heads)
    }

    /// Keeps the file's text in `.teamtypev/trash` when `lost` says the change about to be made
    /// throws most of it away. Costs nothing for small deletions: `lost` is only asked then.
    fn keep_text_before_loss(&mut self, file_path: &RelativePath, lost: impl FnOnce(&str) -> bool) {
        let Some(document::Content::String(text)) = self.crdt_doc.current_file_content(file_path)
        else {
            return;
        };
        if text.len() < trash::MIN_DELETED_CHARS || !lost(text) {
            return;
        }
        let text = text.clone();
        self.trash_count += 1;
        trash::keep(
            &self.app_config.base_dir,
            file_path,
            &text,
            self.trash_count,
        );
    }

    fn remove_file(&mut self, file_path: &RelativePath) {
        if self.owns(file_path) {
            self.keep_text_before_loss(file_path, |text| {
                trash::is_mass_deletion(text.chars().count(), text.chars().count())
            });
            self.crdt_doc.remove_file(file_path);
            self.disk_content.remove(file_path);
        } else {
            self.merge_disk_content(file_path, vec![]);
        }
    }

    /// An editor opens a file that the document does not have and the daemon has not seen on
    /// disk. The editor's text and the file come from one another (the editor read the file;
    /// another program may have written it since; the buffer may hold unsaved text), so what
    /// both have is recorded as the base for merging the file in. Merged from nothing, as for a
    /// file that a peer and another program created separately, that part would be there twice.
    fn record_common_base(&mut self, file_path: &RelativePath, editor_text: &str) {
        if self.disk_content.contains_key(file_path) {
            return;
        }
        let absolute = self.absolute_path_for_file_path(file_path);
        let Ok(bytes) = sandbox::read_file(&self.app_config.base_dir, &absolute) else {
            return;
        };
        let Ok(on_disk) = std::str::from_utf8(&bytes) else {
            return;
        };
        let common: String = crate::types::checked_diff(editor_text, on_disk)
            .into_iter()
            .filter_map(|chunk| match chunk {
                dissimilar::Chunk::Equal(text) => Some(text),
                _ => None,
            })
            .collect();
        // Recorded as a file the document did not have: until the document is saved with it, a
        // restart must take the file for another program's, not for one that peers deleted.
        self.mark_pending([file_path.clone()]);
        // Saved with the document, the base also holds after a restart.
        self.record_merged_base(file_path, common.as_bytes());
        self.disk_content
            .insert(file_path.clone(), common.into_bytes());
    }

    /// Called when a component message is sent "into the core".
    /// Returns the component messages to send back to the editor that sent the component message.
    /// `from_editor` must be `None` if the component message originates from the "CRDT component".
    fn process_component_message(
        &mut self,
        from_editor: Option<EditorId>,
        message: &ComponentMessage,
    ) -> Vec<ComponentMessage> {
        let mut to_editor = vec![];

        match message {
            ComponentMessage::Open { file_path, content } => {
                if self.files_open_in_editors.insert(file_path.clone()) {
                    self.save_files_open_in_editors();
                }
                if let Some(document::Content::String(crdt_content)) =
                    self.current_file_content(file_path)
                {
                    // We want to compare the content sent along with the "open" with the content
                    // that's known to the CRDT.
                    let chunks = crate::types::checked_diff(content, crdt_content);
                    if let [] | [dissimilar::Chunk::Equal(_)] = chunks.as_slice() {
                        // The contents match, nothing to do.
                    } else {
                        // The editor's content and the CRDT content differ. Update the editor to
                        // match.
                        let text_delta: TextDelta = chunks.into();
                        let update_message = ComponentMessage::Edit {
                            file_path: file_path.clone(),
                            delta: text_delta,
                        };

                        to_editor.push(update_message);
                    }
                } else {
                    // The file doesn't exist yet - create it in the Automerge document.
                    self.record_common_base(file_path, content);
                    self.crdt_doc
                        .set_file(document::Content::String(content.clone()), file_path);
                    let _ = self.doc_changed_ping_tx.send(());
                    self.write_file(file_path);
                }
            }
            ComponentMessage::Close { .. } => self.release_files(),
            ComponentMessage::Edit { file_path, delta } => {
                let deleted = delta
                    .0
                    .iter()
                    .map(|op| {
                        if let crate::types::TextOp::Delete(n) = op {
                            *n
                        } else {
                            0
                        }
                    })
                    .sum();
                self.keep_text_before_loss(file_path, |text| {
                    trash::is_mass_deletion(text.chars().count(), deleted)
                });
                self.crdt_doc.apply_delta_to_doc(delta, file_path).expect("Failed to apply delta to document while handling edit ComponentMessage. Probably the delta doesn't fit the document content.");
                let _ = self.doc_changed_ping_tx.send(());
                self.write_file(file_path);
            }
            ComponentMessage::Cursor {
                cursor_id,
                cursor_state,
            } => {
                let next_sequence_number =
                    if let Some(old_cursor_state) = self.ephemeral_states.get_mut(cursor_id) {
                        old_cursor_state.sequence_number + 1
                    } else {
                        0
                    };

                let new_cursor_state = EphemeralMessage {
                    cursor_id: cursor_id.clone(),
                    sequence_number: next_sequence_number,
                    cursor_state: cursor_state.clone(),
                };

                self.ephemeral_states
                    .insert(cursor_id.clone(), new_cursor_state.clone());

                self.put_for_peers(&new_cursor_state);
            }
        }

        self.broadcast_to_editors(from_editor, message);

        to_editor
    }

    // Send component message to all editors, excluding `exclude_id`.
    fn broadcast_to_editors(&mut self, exclude_id: Option<EditorId>, message: &ComponentMessage) {
        let editor_ids: Vec<EditorId> = self.editor_connections.keys().copied().collect();
        for editor_id in editor_ids {
            if Some(editor_id) == exclude_id {
                continue;
            }

            self.send_to_editor(editor_id, message);
        }
    }

    // Returns the protocol messages that should be sent to the editor.
    #[must_use]
    fn process_in_editor(
        &mut self,
        editor_id: EditorId,
        messages: Vec<ComponentMessage>,
    ) -> Vec<EditorProtocolMessageToEditor> {
        let mut all_responses = vec![];
        let Some(connection) = self.editor_connections.get_mut(&editor_id) else {
            return all_responses;
        };

        for message in messages {
            let mut responses = connection.message_from_inside(&message);
            all_responses.append(&mut responses);
        }

        all_responses
    }

    fn send_to_editor(&mut self, editor_id: EditorId, message: &ComponentMessage) {
        let messages_to_editor = self.process_in_editor(editor_id, vec![message.clone()]);

        for message_to_editor in messages_to_editor {
            self.put_for_editor(editor_id, OutgoingMessage::Notification(message_to_editor));
        }
    }

    fn put_for_peers(&mut self, cursor: &EphemeralMessage) {
        for outbox in self.peers.values_mut() {
            outbox.put(cursor.clone());
        }
        let _ = self.doc_changed_ping_tx.send(());
    }

    fn react_to_ephemeral_message(&mut self, cursor: EphemeralMessage) {
        if let Some(existing_state) = self.ephemeral_states.get(&cursor.cursor_id)
            && cursor.sequence_number <= existing_state.sequence_number
        {
            // We've already seen a newer ephemeral message for this cursor_id, thus ignoring
            // this older one.
            return;
        }
        self.put_for_peers(&cursor);
        self.broadcast_to_editors(
            None,
            &ComponentMessage::Cursor {
                cursor_id: cursor.cursor_id.clone(),
                cursor_state: cursor.cursor_state.clone(),
            },
        );
        self.ephemeral_states
            .insert(cursor.cursor_id.clone(), cursor);
    }

    fn maybe_delete_cursor_position(&mut self, cursor_id: &CursorId) {
        let Some(previous) = self.ephemeral_states.get(cursor_id) else {
            return;
        };
        let message = ComponentMessage::Cursor {
            cursor_id: cursor_id.clone(),
            cursor_state: CursorState {
                name: None,
                // Empty ranges clear the cursor. Peers reject an empty path during decoding.
                file_path: previous.cursor_state.file_path.clone(),
                ranges: vec![],
            },
        };

        self.process_component_message(None, &message);

        self.ephemeral_states.remove(cursor_id);
    }

    async fn run(&mut self) {
        let mut retry = tokio::time::interval(WRITE_RETRY_INTERVAL);
        retry.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
        while self.stopping.is_none() || !self.editor_outboxes.is_empty() {
            // Writes that failed or were deferred are retried on every rescan; with no further
            // file events, nothing would trigger one, so also retry on a timer.
            let retry_pending = ((!self.deferred_writes.is_empty()
                || !self.deferred_removals.is_empty())
                && !self.git_running)
                || self.last_save == LastSave::Failed;
            tokio::select! {
                message = self.doc_message_rx.recv() => {
                    let Some(message) = message else { break };
                    let kind = message.kind();
                    let queued = self.doc_message_rx.len() as u64;
                    let timer = perf::timer(kind);
                    self.handle_message(message);
                    timer.done(&[("queued", queued)]);
                }
                // Not a sleep, which every message would start again.
                _ = retry.tick(), if retry_pending => {
                    self.handle_message(DocMessage::RescanFiles);
                }
            }
        }
        debug!("The document's task ends (probably shutting down).");
    }
}

#[cfg(not(test))]
const WRITE_RETRY_INTERVAL: Duration = Duration::from_secs(5);
#[cfg(test)]
const WRITE_RETRY_INTERVAL: Duration = Duration::from_millis(50);

/// This handle knows how to talk to the `DocumentActor` and provides an interface for doing so.
///
/// The main interfaces for doing so is through sending `DocMessage`s with `send_message`.
/// An alternative pathway is to subscribe to documents changes through `subscribe_document_changes`.
///
/// The rest of the methods are used for instrumentation (e.g. by the fuzzer).
#[derive(Clone)]
#[must_use]
pub struct DocumentActorHandle {
    doc_message_tx: DocMessageSender,
    doc_changed_ping_tx: DocChangedSender,
    pub git: git_forward::GitHandle,
    is_host: bool,
    base_dir: PathBuf,
    next_id: Arc<AtomicUsize>,
}

impl DocumentActorHandle {
    pub fn new(app_config: &AppConfig, init: bool, is_host: bool, persist: bool) -> Self {
        // The document task will receive messages on this channel.
        let (doc_message_tx, doc_message_rx) = mpsc::channel(1);

        // The document task will send a ping on this channel whenever it changes.
        // The sync tasks will subscribe to it, and react to it by syncing with the peers.
        let (doc_changed_ping_tx, _doc_changed_ping_rx) = broadcast::channel::<()>(1);

        let timer = perf::timer("doc.startup");
        let mut actor = DocumentActor::new(
            doc_message_rx,
            doc_changed_ping_tx.clone(),
            app_config.clone(),
            init,
            is_host,
            persist,
        );
        timer.done(&[("files", actor.crdt_doc.files().len() as u64)]);

        let git = git_forward::GitHandle::with_policy(app_config.git_identities.clone());
        tokio::spawn(async move { actor.run().await });

        Self {
            doc_message_tx,
            doc_changed_ping_tx,
            git,
            is_host,
            base_dir: app_config.base_dir.clone(),
            next_id: Arc::default(),
        }
    }

    /// A handle whose document actor is already gone, as while the daemon stops.
    #[cfg(test)]
    pub(crate) fn stopped(app_config: &AppConfig) -> Self {
        let (doc_message_tx, _) = mpsc::channel(1);
        let (doc_changed_ping_tx, _) = broadcast::channel::<()>(1);
        Self {
            doc_message_tx,
            doc_changed_ping_tx,
            git: git_forward::GitHandle::with_policy(app_config.git_identities.clone()),
            is_host: false,
            base_dir: app_config.base_dir.clone(),
            next_id: Arc::default(),
        }
    }

    /// The TCP and socket connections will send messages through this when they receive something.
    pub async fn send_message(&self, message: DocMessage) {
        // The document's task is gone only while the daemon stops (its panic would have ended
        // the process): tasks that still run then have nobody left to tell, and must not panic.
        if self.doc_message_tx.send(message).await.is_err() {
            debug!("The document's task has stopped; dropping a message for it.");
        }
    }

    #[must_use]
    pub fn subscribe_document_changes(&self) -> DocChangedReceiver {
        self.doc_changed_ping_tx.subscribe()
    }

    #[must_use]
    pub const fn is_host(&self) -> bool {
        self.is_host
    }

    #[must_use]
    pub fn base_dir(&self) -> &Path {
        &self.base_dir
    }

    /// This document's history ID, and whether it has any files.
    pub async fn history_id(&self) -> (Option<String>, bool) {
        let (response_tx, response_rx) = oneshot::channel();
        self.send_message(DocMessage::HistoryId { response_tx })
            .await;
        response_rx.await.unwrap_or((None, false))
    }

    pub async fn git_heads(&self) -> Vec<ChangeHash> {
        let (response_tx, response_rx) = oneshot::channel();
        self.send_message(DocMessage::GitHeads { response_tx })
            .await;
        response_rx.await.unwrap_or_default()
    }

    pub async fn git_ready(&self, heads: Vec<ChangeHash>) -> Result<bool> {
        let (response_tx, response_rx) = oneshot::channel();
        self.send_message(DocMessage::GitReady { heads, response_tx })
            .await;
        response_rx
            .await
            .unwrap_or_else(|_| Err(anyhow::anyhow!("Document actor stopped")))
    }

    pub async fn git_started(&self, heads: Vec<ChangeHash>, defer: bool) -> Result<bool> {
        let (response_tx, response_rx) = oneshot::channel();
        self.send_message(DocMessage::GitStarted {
            heads,
            defer,
            response_tx,
        })
        .await;
        response_rx
            .await
            .unwrap_or_else(|_| Err(anyhow::anyhow!("Document actor stopped")))
    }

    pub async fn git_finished(&self) -> Result<()> {
        let (response_tx, response_rx) = oneshot::channel();
        self.send_message(DocMessage::GitFinished { response_tx })
            .await;
        response_rx
            .await
            .unwrap_or_else(|_| Err(anyhow::anyhow!("Document actor stopped")))
    }

    pub async fn content(&self) -> Option<document::Content> {
        let (send, recv) = oneshot::channel();
        let message = DocMessage::GetContent { response_tx: send };
        // Ignore send errors, because recv.await will fail anyway.
        let _ = self.doc_message_tx.send(message).await;
        recv.await.expect("DocumentActor task has been killed")
    }

    pub async fn apply_random_delta(&self) {
        let message = DocMessage::RandomEdit;
        self.doc_message_tx
            .send(message)
            .await
            .expect("Failed to send random edit to document task");
    }

    #[must_use]
    /// Numbers a connection of an editor or a peer.
    pub fn next_connection_id(&self) -> usize {
        self.next_id.fetch_add(1, Ordering::Relaxed)
    }
}

#[must_use]
pub struct Daemon {
    pub document_handle: DocumentActorHandle,
    pub address: String,
    socket_path: PathBuf,
    app_config: AppConfig,
    #[expect(dead_code)]
    // We need to store the connection manager in order to keep the connection alive.
    connection_manager: peer::ConnectionManager,
}

/// How long a daemon that stops waits for an editor that does not read, or for a save to work.
const STOP_TIME_LIMIT: Duration = Duration::from_secs(2);

impl Daemon {
    /// Takes no more edits, and returns once every editor was written the answers to the edits
    /// that were saved, or after `STOP_TIME_LIMIT`: an editor that lacks such an answer sends the
    /// edit again after a restart, which doubles its text.
    pub async fn stop(&self) {
        let (response_tx, stopped) = oneshot::channel();
        let message = DocMessage::Stop(response_tx);
        let stop = async {
            self.document_handle.send_message(message).await;
            let _ = stopped.await;
        };
        if tokio::time::timeout(STOP_TIME_LIMIT, stop).await.is_err() {
            warn!(
                "TeamTypeV stops before every editor took its answers: one does not read, or saving failed."
            );
        }
    }

    // Launch the daemon. Optionally, connect to given peer.
    pub async fn new(app_config: AppConfig, init: bool, persist: bool) -> Result<Self> {
        let is_host = app_config.is_host();

        // Before anything is read: without it nothing can tell a directory put in its place.
        sandbox::pin_base_dir(&app_config.base_dir).with_context(|| {
            format!(
                "TeamTypeV does not start, because it cannot open the directory '{}'. Check that it exists and that you may read it",
                app_config.base_dir.display()
            )
        })?;

        let timer = perf::timer("daemon.document_actor");
        let document_handle = DocumentActorHandle::new(&app_config, init, is_host, persist);
        timer.done(&[]);

        let base_dir = &app_config.base_dir;

        // Records the pending timing totals, so that a log sent later is complete even if the
        // process is stopped abruptly.
        tokio::spawn(async {
            loop {
                sleep(Duration::from_secs(20)).await;
                perf::flush();
            }
        });

        // Start socket listener.
        let socket_path = base_dir
            .join(config::CONFIG_DIR)
            .join(config::DEFAULT_SOCKET_NAME);
        editor::spawn_socket_listener(&socket_path, document_handle.clone())?;

        git_forward::start(document_handle.clone())?;

        // Start file watcher.
        spawn_file_watcher(&app_config, document_handle.clone())?;

        // Start connection manager.
        let timer = perf::timer("daemon.endpoint_bind");
        let connection_manager =
            peer::ConnectionManager::new(&app_config, document_handle.clone(), base_dir)
                .await
                .context("Could not start the connection to other people")?;
        timer.done(&[]);
        let address = connection_manager.secret_address();

        if app_config.emit_secret_address {
            info!(
                "{}",
                &docstr!(format!
                    /// Others can connect by putting the following secret address in their .teamtypev/config:
                    ///
                    ///     peer={address}
                    ///
                )
            );
        }
        if app_config.emit_join_code {
            put_secret_address_into_wormhole(address, app_config.magic_wormhole_relay.clone())
                .await;
        }
        if let Some(config::Peer::SecretAddress(ref secret_address)) = app_config.peer {
            let mut n_attempts_left = INITIAL_CONNECT_ATTEMPTS;
            let started = Instant::now();
            let mut attempt = 0u64;
            loop {
                attempt += 1;
                let timer = perf::timer("daemon.initial_connect");
                let result = connection_manager.connect(secret_address.clone()).await;
                timer.done(&[("attempt", attempt), ("ok", u64::from(result.is_ok()))]);
                let Err(err) = result else { break };
                n_attempts_left = n_attempts_left.saturating_sub(1);
                if n_attempts_left == 0 && started.elapsed() >= INITIAL_CONNECT_PATIENCE {
                    return Err(err.context("Failed to connect to specified peer"));
                }
                if format!("{err:#}").contains("known protocol") {
                    return Err(err.context(
                        "The sharer runs a teamtypev version that cannot sync with yours; install the same build on both sides",
                    ));
                }
                warn!("Could not connect to specified peer, retrying: {err:#}");
                sleep(INITIAL_CONNECT_RETRY_DELAY).await;
            }
        }

        Ok(Self {
            document_handle,
            address: address.to_owned(),
            socket_path,
            app_config,
            connection_manager,
        })
    }
}

impl Drop for Daemon {
    fn drop(&mut self) {
        debug!("Daemon dropped, removing socket");

        // The socket may be gone already, with `.teamtypev` or without: stopping goes on.
        if let Err(error) =
            sandbox::remove_file(Path::new(&self.app_config.base_dir), &self.socket_path)
        {
            debug!("Could not remove the editors' socket: {error:#}");
        }
    }
}

// Spawn a file watcher and feed its events to the document_handle.
// In addition, a short timeout after the last event, do a full re-scan, so that we don't miss any
// file changes - the watcher isn't necessarily exhaustive.
fn spawn_file_watcher(app_config: &AppConfig, document_handle: DocumentActorHandle) -> Result<()> {
    let mut event_rx = Watcher::spawn(app_config.clone())?;

    tokio::spawn(async move {
        let debounce_duration = Duration::from_millis(100);

        let debounce_timer = sleep(debounce_duration);
        // Sleep does not implement the Unpin trait, so in order to use it with select!, we have to
        // pin it first (according to the documentation https://docs.rs/tokio/latest/tokio/time/struct.Sleep.html).
        tokio::pin!(debounce_timer);

        let mut rescan_required = false;

        loop {
            tokio::select! {
                maybe_event = event_rx.recv() => {
                    if let Some(watcher_event) = maybe_event {
                        if watcher_event.event_type == WatcherEventType::Lost {
                            // Not about one file: only the look at all files follows.
                            debounce_timer.as_mut().reset(Instant::now() + debounce_duration);
                            rescan_required = true;
                            continue;
                        }
                        if watcher_event.file_path.strip_prefix(document_handle.base_dir())
                            .is_ok_and(git_forward::excluded) {
                            continue;
                        }
                        document_handle
                            .send_message(DocMessage::FromWatcher(watcher_event))
                            .await;

                        debounce_timer.as_mut().reset(Instant::now() + debounce_duration);
                        rescan_required = true;
                    } else {
                        // Watcher terminated. Seems we're shutting down.
                        return;
                    }
                }

                () = &mut debounce_timer, if rescan_required => {
                    document_handle
                        .send_message(DocMessage::RescanFiles)
                        .await;
                    rescan_required = false;
                }
            }
        }
    });
    Ok(())
}

/// What a peer's removal of a file does (`PatchEffect::FileRemoval` in `ReceiveSyncMessage`).
#[derive(PartialEq, Eq, Debug)]
enum RemovalPlan {
    /// The file is not shared (Git-internal): nothing.
    Skip,
    /// No editor has it open and a peer's file of the same name replaced it: written later.
    Rewrite,
    /// No editor has it open, Git is running: removed when Git finishes.
    Defer,
    /// No editor has it open: removed now, unless an outside write wins (`removed_action`).
    RemoveOrMerge,
    /// Some editor has it open: editors get a delete-all; the file stays as the empty text.
    EmptyForEditors,
}

/// Pure decision, mirrored by `removal_step` in the panic-freedom proof (`panic_wired.rs`).
#[expect(clippy::fn_params_excessive_bools)]
fn removal_plan(excluded: bool, owned: bool, exists_after: bool, git_running: bool) -> RemovalPlan {
    if excluded {
        RemovalPlan::Skip
    } else if !owned {
        RemovalPlan::EmptyForEditors
    } else if exists_after {
        RemovalPlan::Rewrite
    } else if git_running {
        RemovalPlan::Defer
    } else {
        RemovalPlan::RemoveOrMerge
    }
}

/// File name prefix of a displaced file kept while `path` is replaced.
fn displaced_prefix(path: &RelativePath) -> String {
    kept_prefix("displaced", path)
}

/// File name prefix in `.teamtypev` of bytes taken out of the place of `path`, for the reason
/// `kind`.
fn kept_prefix(kind: &str, path: &RelativePath) -> String {
    let bytes = pending_core::kept_prefix(kind.as_bytes(), path.display().to_string().as_bytes());
    // `kind` and hex digits: valid UTF-8.
    String::from_utf8(bytes).unwrap_or_default()
}

/// The path of a name made from `kept_prefix(kind, path)` (verified inverse, `pending_core`).
fn parse_kept(kind: &str, name: &str) -> Option<String> {
    String::from_utf8(pending_core::parse_kept(kind.as_bytes(), name.as_bytes())?).ok()
}

fn hex(path: &RelativePath) -> String {
    // Hex digits only: valid UTF-8.
    String::from_utf8(pending_core::hex(path.display().to_string().as_bytes())).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    //use crate::types::factories::*;

    mod document_actor {
        include!("daemon_save_tests.rs");
        include!("daemon_repair_tests.rs");
        use tempfile::{TempDir, tempdir};

        use super::*;

        #[expect(clippy::unused_async)]
        mod races {
            use tempfile::{TempDir, tempdir};

            use super::*;
            include!("daemon_race_tests.rs");
        }
        //use tracing_test::traced_test;

        impl DocumentActor {
            // TODO: Refactor, to reuse stuff from DocumentActorHandle constructor.
            fn setup_for_testing(directory: &TempDir) -> Self {
                // The document task will receive messages on this channel.
                let (_doc_message_tx, doc_message_rx) = mpsc::channel(1);

                // The document task will send a ping on this channel whenever it changes.
                // The sync tasks will subscribe to it, and react to it by syncing with the peers.
                let (doc_changed_ping_tx, _doc_changed_ping_rx) = broadcast::channel::<()>(1);

                Self::new(
                    doc_message_rx,
                    doc_changed_ping_tx,
                    AppConfig {
                        base_dir: directory.path().to_path_buf(),
                        ..Default::default()
                    },
                    true,
                    true,
                    false,
                )
            }

            fn assert_file_content(&self, file_path: &RelativePath, content: &str) {
                assert_eq!(
                    self.current_file_content(file_path),
                    Some(document::Content::String(content.to_string())).as_ref()
                );
            }
        }

        fn setup_filesystem_for_testing() -> TempDir {
            let dir = tempdir().expect("Failed to create temp directory");
            let dir_path = dir.path();
            let file1 = dir_path.join("file1");
            let file2 = dir_path.join("file2");
            let subdir = dir_path.join("sub");
            sandbox::create_dir(dir_path, &subdir).unwrap();
            let file3 = subdir.join("file3");
            sandbox::write_file(dir_path, &file1, b"content1").unwrap();
            sandbox::write_file(dir_path, &file2, b"content2").unwrap();
            sandbox::write_file(dir_path, &file3, b"content3").unwrap();
            dir
        }

        /// The shared directory is moved away and an empty one is at its path: as a mount point
        /// is once its disk went away, or a fresh copy made in its place.
        fn replace_with_an_empty_directory(dir: &Path, away: &Path) {
            std::fs::rename(dir, away.join("moved")).unwrap();
            std::fs::create_dir(dir).unwrap();
        }

        /// A rescan then took every file for deleted, and the others' files were deleted with
        /// the next sync. Now the daemon stops and nothing is deleted, written or saved.
        #[tokio::test]
        async fn a_replaced_shared_directory_stops_the_daemon_and_deletes_nothing() {
            let dir = setup_filesystem_for_testing();
            let away = tempdir().unwrap();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            actor.read_current_content_from_dir(true);
            replace_with_an_empty_directory(dir.path(), away.path());

            actor.handle_message(DocMessage::RescanFiles);

            actor.assert_file_content(&RelativePath::new("file1"), "content1");
            actor.assert_file_content(&RelativePath::new("sub/file3"), "content3");
            assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
            assert!(actor.base_lost);
        }

        /// The same in the middle of a rescan, which then has taken files for deleted already:
        /// no message for a peer is made from that.
        #[tokio::test]
        async fn a_shared_directory_replaced_during_a_rescan_sends_nothing() {
            for point in 0..6 {
                let dir = setup_filesystem_for_testing();
                let away = tempdir().unwrap();
                let mut actor = DocumentActor::setup_for_testing(&dir);
                actor.read_current_content_from_dir(true);
                let (base, moved_to) = (dir.path().to_path_buf(), away.path().to_path_buf());
                sandbox::fault::arm_at_any_point(
                    dir.path(),
                    point,
                    sandbox::fault::Action::Outside(Box::new(move || {
                        replace_with_an_empty_directory(&base, &moved_to);
                    })),
                );

                actor.handle_message(DocMessage::RescanFiles);
                assert!(sandbox::fault::disarm(), "point {point} was not reached");

                let (response_tx, response_rx) = oneshot::channel();
                actor.handle_message(DocMessage::GenerateSyncMessage {
                    peer_id: 0,
                    state: SyncState::new(),
                    response_tx,
                });
                assert!(
                    response_rx.await.is_err(),
                    "point {point}: a message was made"
                );
            }
        }

        #[test]
        fn read_contents_from_dir() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);

            actor.read_current_content_from_dir(true);

            actor.assert_file_content(&RelativePath::new("file1"), "content1");
            actor.assert_file_content(&RelativePath::new("file2"), "content2");
            actor.assert_file_content(&RelativePath::new("sub/file3"), "content3");
        }

        fn restart(dir: &TempDir) -> DocumentActor {
            let (_tx, rx) = mpsc::channel(1);
            let (ping, _ping_rx) = broadcast::channel::<()>(1);
            DocumentActor::new(
                rx,
                ping,
                AppConfig {
                    base_dir: dir.path().to_path_buf(),
                    ..Default::default()
                },
                false,
                true,
                true,
            )
        }

        /// A crash after a peer's edit was saved in the document but before it reached the file
        /// (for example while Git ran and the write was deferred) must not revert that edit.
        #[tokio::test]
        async fn restart_keeps_saved_edits_not_yet_on_disk() {
            let dir = setup_filesystem_for_testing();
            let mut actor = restart(&dir);
            let file1 = RelativePath::new("file1");
            let new_file = RelativePath::new("peer-new");
            // A peer's sync message arrives while Git runs, so the write is deferred; the
            // document is saved; then the daemon dies.
            actor.git_running = true;
            let mut peer = Document::load(&actor.crdt_doc.save());
            let _ = peer.update_text("content1 plus peer", &file1);
            peer.set_file(document::Content::String("fresh".into()), &new_file);
            let mut peer_state = SyncState::new();
            let mut own_state = SyncState::new();
            for _ in 0..6 {
                if let Some(message) = peer.generate_sync_message(&mut peer_state) {
                    let (tx, rx) = oneshot::channel();
                    actor.handle_message(DocMessage::ReceiveSyncMessage {
                        message,
                        state: own_state,
                        response_tx: tx,
                    });
                    own_state = rx.await.unwrap();
                }
                if let Some(message) = actor.crdt_doc.generate_sync_message(&mut own_state) {
                    let _ = peer.receive_sync_message_log_patches(message, &mut peer_state);
                }
            }
            assert!(actor.crdt_doc.file_exists(&new_file));
            actor.persist().unwrap();
            drop(actor);
            // Git changed another file and a different line meanwhile.
            std::fs::write(dir.path().join("file2"), "git made this").unwrap();
            std::fs::write(dir.path().join("file1"), "local content1").unwrap();

            let actor = restart(&dir);
            actor.assert_file_content(&RelativePath::new("file2"), "git made this");
            actor.assert_file_content(&new_file, "fresh");
        }

        /// A peer's deletion received while Git ran, whose removal then fails, is retried; the
        /// rescans meanwhile must not read the leftover file as a new outside file.
        #[tokio::test]
        async fn failed_removal_after_git_is_retried_not_resurrected() {
            use std::os::unix::fs::PermissionsExt;
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let file1 = RelativePath::new("file1");
            actor.git_running = true;
            actor.crdt_doc.remove_file(&file1);
            actor.deferred_removals.insert(file1.clone());
            let set_mode = |mode| {
                std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(mode))
                    .unwrap();
            };
            set_mode(0o555);
            actor.finish_git().unwrap();
            assert!(dir.path().join("file1").exists());
            actor.handle_message(DocMessage::RescanFiles);
            assert!(!actor.crdt_doc.file_exists(&file1));
            set_mode(0o755);
            actor.handle_message(DocMessage::RescanFiles);
            assert!(!actor.crdt_doc.file_exists(&file1));
            assert!(!dir.path().join("file1").exists());
        }

        /// The document fails to save right after a write displaced an outside edit. The record
        /// of the disk bytes must then be what the write put there; a stale record made the
        /// watcher event of our own write merge it as an outside edit that reverts the outside
        /// edit just merged.
        #[test]
        fn failed_save_after_displacing_an_outside_edit_keeps_it() {
            let dir = setup_filesystem_for_testing();
            let mut actor = restart(&dir);
            let path = RelativePath::new("file1");
            actor.read_current_content_from_dir(false);
            assert_eq!(actor.disk_content.get(&path), Some(&b"content1".to_vec()));
            // A peer's change arrives, and the user edits the file before the daemon writes it.
            let _ = actor.crdt_doc.update_text("shared\ncontent1", &path);
            // The outside write lands after `write_file_now` read the disk, so the write
            // displaces it (`ensure_file_has_bytes` called as from inside the write loop).
            std::fs::write(dir.path().join("file1"), "content1\noutside").unwrap();
            actor.persist_successes_left = Some(1);
            assert!(
                actor
                    .ensure_file_has_bytes(&path, b"shared\ncontent1")
                    .is_err()
            );
            actor.deferred_writes.insert(path.clone());
            actor.persist_successes_left = None;
            actor.retry_save().unwrap();
            // Watcher event of the write, then the retry of the pending write.
            actor.file_created_or_changed(&path);
            actor.try_write_file(&path).unwrap();
            actor.file_created_or_changed(&path);
            actor.assert_file_content(&path, "shared\ncontent1\noutside");
            assert_eq!(
                std::fs::read_to_string(dir.path().join("file1")).unwrap(),
                "shared\ncontent1\noutside"
            );
        }

        /// The same without a kept copy of the removed file (a daemon that does not persist): the
        /// daemon took the file away itself, so its absence is not a deletion by the user.
        #[test]
        fn removal_without_a_kept_copy_keeps_a_write_that_landed_after_the_last_look() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            actor.read_current_content_from_dir(true);
            actor.crdt_doc.remove_file(&path);
            std::fs::write(dir.path().join("file1"), "content1\nlate").expect("written");
            actor.remove_disk_file(&path);
            assert_eq!(
                std::fs::read_to_string(dir.path().join("file1"))
                    .ok()
                    .as_deref(),
                Some("content1\nlate")
            );
            actor.assert_file_content(&path, "content1\nlate");
        }

        /// A file is deleted right after it changed, and the daemon looks only then: the missing
        /// file is the user's deletion, not a file that cannot be read.
        #[test]
        fn a_change_event_for_a_file_that_is_gone_is_its_removal() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            actor.read_current_content_from_dir(true);
            std::fs::remove_file(dir.path().join("file1")).expect("removed");
            actor.file_created_or_changed(&path);
            assert!(actor.current_file_content(&path).is_none());
            assert!(!actor.disk_content.contains_key(&path));
        }

        /// The daemon stops: the document's task is dropped while other tasks still run. A
        /// message one of them sends then is dropped, where it used to panic.
        #[test]
        fn a_message_for_a_stopped_document_task_is_dropped() {
            let dir = setup_filesystem_for_testing();
            let runtime = || {
                tokio::runtime::Builder::new_current_thread()
                    .enable_all()
                    .build()
                    .expect("a runtime")
            };
            let app_config = AppConfig {
                base_dir: dir.path().to_path_buf(),
                ..Default::default()
            };
            let stopping = runtime();
            let handle = stopping
                .block_on(async { DocumentActorHandle::new(&app_config, true, true, false) });
            drop(stopping);
            runtime().block_on(handle.send_message(DocMessage::RandomEdit));
        }

        /// A daemon that stopped with no file open in an editor left no list of open files. The
        /// next start finds none, which is no failure: it warns of nothing and writes no list.
        #[test]
        fn a_start_without_a_list_of_open_files_is_no_failure() {
            let dir = setup_filesystem_for_testing();
            let mut actor = restart(&dir);
            actor.persist().expect("saved");
            let list = actor.open_files_list();
            drop(actor);
            assert!(!list.exists());
            drop(restart(&dir));
            assert!(
                !list.exists(),
                "the start took the missing list for a failure"
            );
        }

        /// An outside write lands after the daemon last looked at the file and before it removes
        /// the file for a peer's deletion (what the unlink used to lose): the removal returns
        /// the removed bytes, and a difference is merged and written back.
        #[test]
        fn removal_keeps_a_write_that_landed_after_the_last_look() {
            let dir = setup_filesystem_for_testing();
            let mut actor = restart(&dir);
            let path = RelativePath::new("file1");
            actor.read_current_content_from_dir(false);
            assert_eq!(actor.disk_content.get(&path), Some(&b"content1".to_vec()));
            actor.crdt_doc.remove_file(&path);
            std::fs::write(dir.path().join("file1"), "content1\nlate").unwrap();
            actor.remove_disk_file(&path);
            assert_eq!(
                std::fs::read_to_string(dir.path().join("file1")).unwrap(),
                "content1\nlate"
            );
            actor.assert_file_content(&path, "content1\nlate");
            // No removal leaves its temporary file behind.
            let leftovers: Vec<_> = std::fs::read_dir(dir.path().join(".teamtypev"))
                .map(|d| {
                    d.flatten()
                        .filter(|e| e.file_name().to_string_lossy().contains("removed"))
                        .count()
                })
                .into_iter()
                .collect();
            assert_eq!(leftovers, vec![0]);
        }

        /// The daemon dies at any point of removing a file that a peer deleted, after another
        /// program wrote to the file and before the daemon saw that. After the restart that
        /// program's text is in the file and shared: it is not left in a temporary file.
        #[test]
        fn a_crash_while_removing_a_file_keeps_a_write_the_daemon_had_not_seen() {
            for after in 0..60 {
                let dir = setup_filesystem_for_testing();
                let mut actor = restart(&dir);
                let path = RelativePath::new("file1");
                actor.persist().expect("saved");
                // A peer's deletion arrives and is saved.
                actor.mark_pending([path.clone()]);
                actor.crdt_doc.remove_file(&path);
                actor.persist().expect("saved");
                std::fs::write(dir.path().join("file1"), "content1\nlate").expect("written");
                sandbox::fault::arm_at_any_point(dir.path(), after, sandbox::fault::Action::Crash);
                actor.remove_disk_file(&path);
                let crashed = sandbox::fault::disarm();
                drop(actor);
                let restarted = restart(&dir);
                assert_eq!(
                    std::fs::read_to_string(dir.path().join("file1"))
                        .ok()
                        .as_deref(),
                    Some("content1\nlate"),
                    "died at point {after}"
                );
                restarted.assert_file_content(&path, "content1\nlate");
                if !crashed {
                    return;
                }
            }
            panic!("the removal never finished");
        }

        /// A restart merges what another program wrote to a file while the daemon was down. If
        /// the daemon dies again right after recording a peer's change to that file, before its
        /// next save, the record's base is the file with that text: the saved document must hold
        /// it too, or the next restart writes the older saved text over the file.
        #[test]
        fn a_second_crash_right_after_a_restart_keeps_what_the_restart_merged() {
            let dir = setup_filesystem_for_testing();
            let path = RelativePath::new("file1");
            let mut actor = restart(&dir);
            actor.persist().expect("saved");
            drop(actor);
            std::fs::write(dir.path().join("file1"), "content1\noffline").expect("written");
            let mut actor = restart(&dir);
            actor.assert_file_content(&path, "content1\noffline");
            // A peer's change arrives and is recorded; the daemon dies before saving.
            actor.mark_pending([path.clone()]);
            actor.crdt_doc.update_text("peer\ncontent1\noffline", &path);
            drop(actor);
            let restarted = restart(&dir);
            restarted.assert_file_content(&path, "content1\noffline");
            assert_eq!(
                std::fs::read_to_string(dir.path().join("file1")).expect("file"),
                "content1\noffline"
            );
        }

        /// A peer may set the history id to empty bytes; reading it must not panic.
        #[tokio::test]
        async fn empty_history_id_from_a_peer_does_not_crash() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            actor.crdt_doc.set_file(
                document::Content::Bytes(vec![]),
                &RelativePath::new(HISTORY_ID),
            );
            let (response_tx, response_rx) = oneshot::channel();
            actor.handle_message(DocMessage::HistoryId { response_tx });
            assert!(response_rx.await.is_ok());
        }

        #[test]
        fn hostile_peer_paths_do_not_crash_rescan_or_escape() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            for key in [
                "../escape-by-dotdot",
                "/tmp/tt-escape-abs",
                "a/../../escape2",
            ] {
                actor.crdt_doc.set_file(
                    document::Content::String("x".into()),
                    &RelativePath::new(key),
                );
            }
            actor.read_current_content_from_dir(false);
            for key in [
                "../escape-by-dotdot",
                "/tmp/tt-escape-abs",
                "a/../../escape2",
            ] {
                actor.write_file(&RelativePath::new(key));
            }
            assert!(
                !dir.path()
                    .parent()
                    .unwrap()
                    .join("escape-by-dotdot")
                    .exists()
            );
            assert!(!Path::new("/tmp/tt-escape-abs").exists());
        }

        #[tokio::test]
        async fn cursor_removal_round_trips_between_peers() -> Result<()> {
            use crate::peer::sync::PeerMessage;
            use crate::types::{Position, Range};

            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let (outbox, _alive) = PeerOutbox::new();
            actor.handle_message(DocMessage::NewPeer(0, outbox));
            let id = String::from("editor");
            let path = RelativePath::new("file1");
            actor.ephemeral_states.insert(
                id.clone(),
                EphemeralMessage {
                    cursor_id: id.clone(),
                    sequence_number: 7,
                    cursor_state: CursorState {
                        name: Some("Ann".into()),
                        file_path: path.clone(),
                        ranges: vec![Range {
                            start: Position::default(),
                            end: Position::default(),
                        }],
                    },
                },
            );
            actor.maybe_delete_cursor_position(&id);
            let mut sent = actor.peers.get_mut(&0).context("connected")?.take();
            assert_eq!(sent.len(), 1);
            let bytes = postcard::to_allocvec(&PeerMessage::Ephemeral(sent.remove(0)))?;
            let PeerMessage::Ephemeral(clear) = postcard::from_bytes(&bytes)? else {
                anyhow::bail!("Expected a cursor update");
            };
            assert_eq!(clear.cursor_id, id);
            assert_eq!(clear.sequence_number, 8);
            assert_eq!(clear.cursor_state.file_path, path);
            assert_eq!(clear.cursor_state.ranges, [] as [Range; 0]);
            actor.maybe_delete_cursor_position(&id);
            assert!(actor.peers[&0].is_empty());
            Ok(())
        }

        /// After a reconnection the other's cursor was missing until its owner moved it.
        #[tokio::test]
        async fn a_new_peer_gets_the_cursors_of_this_daemons_editors() {
            use crate::types::{Position, Range};

            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            actor.handle_message(DocMessage::NewEditorConnection(1));
            let here = actor.cursor_id(1);
            for cursor_id in [here.clone(), "of-someone-who-left".into()] {
                actor.ephemeral_states.insert(
                    cursor_id.clone(),
                    EphemeralMessage {
                        cursor_id,
                        sequence_number: 7,
                        cursor_state: CursorState {
                            name: Some("Ann".into()),
                            file_path: RelativePath::new("file1"),
                            ranges: vec![Range {
                                start: Position::default(),
                                end: Position::default(),
                            }],
                        },
                    },
                );
            }
            let (outbox, _alive) = PeerOutbox::new();
            actor.handle_message(DocMessage::NewPeer(0, outbox));
            let sent = actor.peers.get_mut(&0).expect("connected").take();
            let owners: Vec<_> = sent.into_iter().map(|cursor| cursor.cursor_id).collect();
            assert_eq!(owners, [here]);
        }

        /// A peer chooses the path of its cursor. Cursors at paths that name no shared file
        /// (`..`, absolute, empty) reached `expect` in the editor connection and crashed every
        /// daemon with an editor open.
        #[tokio::test]
        async fn a_peers_cursor_at_an_invalid_path_does_not_crash_the_daemon() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let (_uri, mut reader) = open_test_editor(&mut actor, &RelativePath::new("file1"));
            for (n, path) in ["../x", "/etc/passwd", "", "a/./b", "a//b"]
                .into_iter()
                .enumerate()
            {
                actor.handle_message(DocMessage::ReceiveEphemeral(EphemeralMessage {
                    cursor_id: "peer".into(),
                    sequence_number: n,
                    cursor_state: CursorState {
                        name: None,
                        file_path: RelativePath::new(path),
                        ranges: vec![],
                    },
                }));
            }
            // A valid cursor still reaches the editor.
            actor.handle_message(DocMessage::ReceiveEphemeral(EphemeralMessage {
                cursor_id: "peer".into(),
                sequence_number: 99,
                cursor_state: CursorState {
                    name: None,
                    file_path: RelativePath::new("file1"),
                    ranges: vec![],
                },
            }));
            let received = format!("{:?}", received(&mut actor, &mut reader));
            assert_eq!(received.matches("Cursor {").count(), 1, "{received}");
        }

        /// Writing many files clears their pending records with one rewrite of the list: one
        /// rewrite per file made a join of thousands of files quadratic.
        #[test]
        fn batched_writes_clear_pending_records_together() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            actor.persist = true;
            std::fs::create_dir_all(dir.path().join(".teamtypev")).expect("dir");
            let paths: Vec<RelativePath> = (0..50)
                .map(|n| RelativePath::new(&format!("many/file{n}")))
                .collect();
            for path in &paths {
                actor.crdt_doc.update_text("content\n", path);
            }
            actor.mark_pending(paths.iter().cloned());
            assert_eq!(actor.read_pending().len(), paths.len());
            let list = actor.pending_list();
            let before = std::fs::metadata(&list).expect("list").len();
            actor.write_files_batched(paths.iter().cloned());
            assert!(
                actor.read_pending().is_empty(),
                "records left after the writes"
            );
            assert!(std::fs::metadata(&list).expect("list").len() < before);
            for path in &paths {
                assert_eq!(
                    std::fs::read_to_string(dir.path().join(path.display().to_string()))
                        .expect("written"),
                    "content\n"
                );
            }
            assert!(actor.unmark_batch.is_none());
        }

        #[test]
        fn hostile_recovery_lists_do_not_crash_startup() {
            let dir = setup_filesystem_for_testing();
            let actor = DocumentActor::setup_for_testing(&dir);
            std::fs::create_dir_all(dir.path().join(".teamtypev")).expect("dir");
            std::fs::write(actor.open_files_list(), "..\n/x\n\n\na/./b\n").expect("list");
            actor.check_files_left_open();
            let pending = vec![("../x".to_string(), None::<Vec<u8>>), (String::new(), None)];
            std::fs::write(
                actor.pending_list(),
                postcard::to_allocvec(&pending).expect("encode"),
            )
            .expect("pending");
            assert!(actor.load_pending().is_empty());
        }

        #[tokio::test]
        async fn edits_queued_while_dropping_a_dead_editor_are_still_sent() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let uri = actor
                .absolute_path_for_file_path(&path)
                .to_file_uri()
                .to_string();
            for id in [1, 2] {
                let _reader = connect_test_editor(&mut actor, id);
                actor
                    .react_to_message_from_editor(
                        id,
                        &EditorProtocolMessageFromEditor::Open {
                            uri: uri.clone(),
                            content: "content1".into(),
                            saves_file: false,
                            daemon_writes: true,
                            session: None,
                        },
                    )
                    .expect("open");
            }
            // Editor 1 disconnects; a write is merged, and another lands before the broadcast.
            std::fs::write(dir.path().join("file1"), "first outside write").expect("write");
            actor.file_created_or_changed(&path);
            std::fs::write(dir.path().join("file1"), "second outside write, longer")
                .expect("write");
            actor.close_editor(1);
            actor.save_and_hand_over();
            assert_eq!(actor.disk_edits.len(), 0, "edits stayed queued");
            let Some(document::Content::String(shared)) = actor.current_file_content(&path) else {
                panic!("shared text")
            };
            assert_eq!(
                actor.editor_connections[&2].server_text(&path),
                Some(shared.as_str())
            );
        }

        /// `conn_core` per-editor sessions with three editors: two on one file, one on another.
        #[tokio::test]
        async fn three_editors_keep_their_own_sessions() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let (a, b) = (RelativePath::new("file1"), RelativePath::new("file2"));
            let uri = |path: &RelativePath| {
                actor
                    .absolute_path_for_file_path(path)
                    .to_file_uri()
                    .to_string()
            };
            let (uri_a, uri_b) = (uri(&a), uri(&b));
            let mut readers = vec![];
            for (id, uri, content) in [
                (1, &uri_a, "content1"),
                (2, &uri_a, "content1"),
                (3, &uri_b, "content2"),
            ] {
                readers.push(connect_test_editor(&mut actor, id));
                let open = EditorProtocolMessageFromEditor::Open {
                    uri: uri.clone(),
                    content: content.into(),
                    saves_file: false,
                    daemon_writes: true,
                    session: None,
                };
                actor.react_to_message_from_editor(id, &open).expect("open");
            }
            let owns = |actor: &DocumentActor, id: EditorId, path: &RelativePath| {
                actor.editor_connections[&id].owns(path)
            };
            assert!(!actor.owns(&a) && !actor.owns(&b));
            let edit = |revision, delta| EditorProtocolMessageFromEditor::Edit {
                uri: uri_a.clone(),
                revision,
                delta,
                session: None,
                n: None,
            };
            // Editor 1's edit is out of range: only editor 1 forgets `file1`.
            let bad = edit(
                0,
                crate::types::factories::ed_delta_single((5, 0), (5, 0), "x"),
            );
            assert!(actor.react_to_message_from_editor(1, &bad).is_err());
            actor.release_files();
            assert!(!owns(&actor, 1, &a) && owns(&actor, 2, &a) && owns(&actor, 3, &b));
            assert!(!actor.owns(&a) && actor.files_open_in_editors.contains(&a));
            // Editor 2's session still works.
            let typed = edit(
                0,
                crate::types::factories::ed_delta_single((0, 0), (0, 0), "X"),
            );
            actor.react_to_message_from_editor(2, &typed).expect("edit");
            // Editor 2's connection closes: `file1` is released and written, `file2` stays held.
            actor.editor_connections.remove(&2);
            actor.release_files();
            assert!(actor.owns(&a) && !actor.files_open_in_editors.contains(&a));
            let disk = std::fs::read_to_string(dir.path().join("file1")).expect("read");
            assert_eq!(disk, "Xcontent1");
            assert!(owns(&actor, 3, &b) && !actor.owns(&b));
            assert!(actor.files_open_in_editors.contains(&b));
            drop(readers);
        }

        /// The failure the queue leak caused: a peer's sync delta, relative to a text that includes
        /// the leaked edit, reached an editor that had not been told the edit, and its OT server
        /// panicked in `message_from_inside`.
        #[tokio::test]
        async fn sync_delta_does_not_overtake_edits_left_by_a_dead_editor() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let uri = actor
                .absolute_path_for_file_path(&path)
                .to_file_uri()
                .to_string();
            for id in [1, 2] {
                let _reader = connect_test_editor(&mut actor, id);
                actor
                    .react_to_message_from_editor(
                        id,
                        &EditorProtocolMessageFromEditor::Open {
                            uri: uri.clone(),
                            content: "content1".into(),
                            saves_file: false,
                            daemon_writes: true,
                            session: None,
                        },
                    )
                    .expect("open");
            }
            // A peer with the same history; finish the sync handshake so one message carries a change.
            let mut peer = Document::load(&actor.crdt_doc.save());
            let mut peer_state = SyncState::new();
            let mut actor_state = SyncState::new();
            for _ in 0..6 {
                if let Some(message) = peer.generate_sync_message(&mut peer_state) {
                    let (tx, rx) = oneshot::channel();
                    actor.handle_message(DocMessage::ReceiveSyncMessage {
                        message,
                        state: std::mem::replace(&mut actor_state, SyncState::new()),
                        response_tx: tx,
                    });
                    actor_state = rx.await.expect("state");
                }
                let (tx, rx) = oneshot::channel();
                actor.handle_message(DocMessage::GenerateSyncMessage {
                    peer_id: 0,
                    state: std::mem::replace(&mut actor_state, SyncState::new()),
                    response_tx: tx,
                });
                let (state, message, _) = rx.await.expect("state");
                actor_state = state;
                if let Some(message) = message {
                    let _ = peer.receive_sync_message_log_patches(message, &mut peer_state);
                }
            }
            // Editor 1 disconnects; two outside writes are merged while its removal is handled.
            std::fs::write(dir.path().join("file1"), "first outside write").expect("write");
            actor.file_created_or_changed(&path);
            std::fs::write(
                dir.path().join("file1"),
                "second outside write, much longer",
            )
            .expect("write");
            actor.close_editor(1);
            actor.save_and_hand_over();
            // The peer edits the end of the text it knows; its delta is based on the merged text.
            peer.update_text("content1 and the peer's tail", &path);
            let message = peer
                .generate_sync_message(&mut peer_state)
                .expect("sync message with the peer's edit");
            let (tx, rx) = oneshot::channel();
            actor.handle_message(DocMessage::ReceiveSyncMessage {
                message,
                state: actor_state,
                response_tx: tx,
            });
            let _ = rx.await;
            assert_eq!(actor.disk_edits.len(), 0);
            let Some(document::Content::String(shared)) = actor.current_file_content(&path) else {
                panic!("shared text")
            };
            assert_eq!(
                actor.editor_connections[&2].server_text(&path),
                Some(shared.as_str())
            );
        }

        #[tokio::test]
        async fn outside_write_is_merged_before_saving_an_open_file() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let uri = actor
                .absolute_path_for_file_path(&path)
                .to_file_uri()
                .to_string();
            let _reader = connect_test_editor(&mut actor, 1);
            actor
                .react_to_message_from_editor(
                    1,
                    &EditorProtocolMessageFromEditor::Open {
                        uri: uri.clone(),
                        content: "content1".into(),
                        saves_file: false,
                        daemon_writes: true,
                        session: None,
                    },
                )
                .expect("open");
            for n in 0..20 {
                let old = match actor.current_file_content(&path) {
                    Some(document::Content::String(text)) => text.clone(),
                    _ => panic!("shared text"),
                };
                let outside = format!("{old}\noutside-{n}");
                std::fs::write(dir.path().join("file1"), &outside).expect("outside write");
                let shared = format!("typed-{n}\n{old}");
                let delta = TextDelta::from(crate::types::checked_diff(&old, &shared));
                let (message, _) = actor
                    .editor_connections
                    .get_mut(&1)
                    .expect("editor")
                    .message_from_editor(
                        true,
                        &EditorProtocolMessageFromEditor::Edit {
                            uri: uri.clone(),
                            revision: n,
                            delta: crate::types::EditorTextDelta::try_from_delta(delta, &old)
                                .expect("editor delta"),
                            session: None,
                            n: None,
                        },
                    )
                    .expect("local edit before watcher delivery");
                let ComponentMessage::Edit { delta, .. } = message else {
                    panic!("edit")
                };
                actor
                    .crdt_doc
                    .apply_delta_to_doc(&delta, &path)
                    .expect("typing before watcher delivery");
                if n % 2 == 0 {
                    actor.flush_git_files().expect("Git flush");
                    actor.send_disk_edits();
                } else {
                    actor
                        .react_to_message_from_editor(
                            1,
                            &EditorProtocolMessageFromEditor::Save { uri: uri.clone() },
                        )
                        .expect("save");
                }
                let expected = format!("typed-{n}\n{outside}");
                actor.assert_file_content(&path, &expected);
                assert_eq!(
                    std::fs::read_to_string(dir.path().join("file1")).expect("disk"),
                    expected
                );
            }
            std::fs::write(dir.path().join("file1"), [0xff]).expect("outside binary write");
            for message in [
                EditorProtocolMessageFromEditor::Save { uri: uri.clone() },
                EditorProtocolMessageFromEditor::Edit {
                    uri,
                    revision: 20,
                    delta: crate::types::EditorTextDelta(vec![]),
                    session: None,
                    n: None,
                },
            ] {
                assert!(actor.react_to_message_from_editor(1, &message).is_err());
                assert_eq!(
                    std::fs::read(dir.path().join("file1")).expect("binary"),
                    [0xff]
                );
            }
            actor
                .react_to_message_from_editor(
                    1,
                    &EditorProtocolMessageFromEditor::DaemonWriter { named_edits: false },
                )
                .expect("actor remains alive");
        }
    }
}
