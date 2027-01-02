// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::HashMap;
use std::fmt;
use std::iter::repeat_with;
use std::path::{Path, PathBuf};
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};
use automerge::ChangeHash;
use automerge::sync::{Message as AutomergeSyncMessage, State as SyncState};
use docstr::docstr;
use rand::RngExt;
use tokio::{
    sync::{broadcast, mpsc, oneshot},
    time::{sleep, sleep_until},
};
use tracing::{debug, error, info, warn};

use crate::config::{self, AppConfig};
use crate::document::{self, HISTORY_ID};
use crate::editor::{self, EditorId};
use crate::editor_connection::EditorConnection;
use crate::editor_protocol::{
    EditorProtocolMessageError, EditorProtocolMessageFromEditor, EditorProtocolMessageToEditor,
    IncomingMessage, JSONRPCId, JSONRPCResponse, OutgoingMessage, Version,
};
use crate::files::{Change, Files, Outside};
use crate::git_forward;
use crate::named_edits::{Forgotten, NamedEdits};
use crate::outbox::{EditorOutbox, MAX_WAITING_BYTES, PeerOutbox};
use crate::path::{FileUri, RelativePath};
use crate::peer;
use crate::perf;
use crate::sandbox;
use crate::start;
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
/// Exists while a first join has not yet received everything its sharer has, so that a daemon
/// stopped in between goes on as one. See `Joining`.
const JOINING_MARKER: &str = ".teamtypev/joining";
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
    /// Looks at all files.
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

/// This Actor is responsible for applying changes to the document asynchronously.
///
/// Any `DocMessage` that is emitted via `DocumentActorHandle` should have an effect eventually.
///
/// `Files` has the document and the files on the disk, and saves both. What this adds: whom to tell
/// what. An editor hears of every change of the document before its own next message is handled;
/// answers, texts and files follow a save (`files::Saved`).
#[must_use]
pub struct DocumentActor {
    doc_message_rx: mpsc::Receiver<DocMessage>,
    doc_changed_ping_tx: DocChangedSender,
    files: Files,
    editor_connections: HashMap<EditorId, EditorConnection>,
    named_edits: NamedEdits<RelativePath>,
    /// Also of editors that were disconnected but have not taken everything yet: one that lacked
    /// the answer to an edit would send it again, or give the text up, when it reconnects.
    editor_outboxes: HashMap<EditorId, EditorOutbox>,
    /// The daemon stops, which its sender waits for.
    stopping: Option<oneshot::Sender<()>>,
    peers: HashMap<PeerId, PeerOutbox>,
    ephemeral_states: HashMap<CursorId, EphemeralMessage>,
    app_config: AppConfig,
    /// The shared directory as it was at the start: see `base_is_gone`.
    base_id: Option<sandbox::DirectoryId>,
    /// The shared directory is no longer the one this daemon started in; it does nothing more.
    base_lost: bool,
    joining: Joining,
    /// What the watcher named since the last look.
    seen: Vec<RelativePath>,
    /// When to list the files on the disk and look at all.
    rescan_at: Option<Instant>,
    /// When the files had what the document has. The first look is never put off.
    files_at: Option<Instant>,
    /// Requests that wait until every file counts, in the order in which they came.
    waiting: Vec<(Request, Instant)>,
    /// What editors sent from an `open` of a file on, while the document does not yet have what
    /// that file holds: handled once it does, or at the time.
    held: HashMap<EditorId, (RelativePath, Instant, Vec<IncomingMessage>)>,
    /// What the peers were told that they can ask for.
    told_heads: Vec<ChangeHash>,
    /// A peer asked while saving failed.
    owes_peers: bool,
    /// Tests move their clock on instead of waiting.
    #[cfg(test)]
    ahead: Duration,
}

/// A first join that has not yet received everything its sharer has. Until then no file of the
/// directory is made a shared file: the sharer may have a file of the same name, which wins.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Joining {
    No,
    Yes,
    /// The document has everything. The files here that differ still have to make way for it.
    CaughtUp,
}

/// Is answered once no file waits to be quiet, so once the document has what the files had when it
/// came; or after `MAX_WAIT`, as some program may write all the time.
enum Request {
    Save(EditorId, JSONRPCId, RelativePath),
    GitHeads(oneshot::Sender<Vec<ChangeHash>>),
    GitReady(oneshot::Sender<Result<bool>>),
    GitStarted {
        defer: bool,
        response_tx: oneshot::Sender<Result<bool>>,
    },
    GitFinished(oneshot::Sender<Result<()>>),
}

/// Longer than `files::QUIET_WITHOUT_TEXT`, shorter than the 10 s that Git's callers wait.
const MAX_WAIT: Duration = Duration::from_secs(5);
/// How long the files may be behind the document while messages wait.
const MAX_BEHIND: Duration = Duration::from_millis(50);
/// A directory could not be read: the files that are new in it are found later.
const RELIST: Duration = Duration::from_secs(60);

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

fn refusal(message: impl Into<String>) -> EditorProtocolMessageError {
    EditorProtocolMessageError {
        code: -1,
        message: message.into(),
        data: None,
    }
}

impl DocumentActor {
    /// # Errors
    ///
    /// See `start::open`.
    fn new(
        doc_message_rx: mpsc::Receiver<DocMessage>,
        doc_changed_ping_tx: DocChangedSender,
        app_config: AppConfig,
        init: bool,
        is_host: bool,
    ) -> Result<Self> {
        let base_dir = &app_config.base_dir;
        let now = Instant::now();
        let id = start::load_id(base_dir)?;
        let mut files = start::open(base_dir, now, &id, app_config.username.as_deref(), init)?;
        git_forward::remove_old_hook(base_dir);
        for path in files.doc().files() {
            if git_forward::excluded(&path) && !document::is_internal(&path) {
                files.put(&path, None);
            }
        }
        let history_id = RelativePath::new(HISTORY_ID);
        let has_history = files.doc().file_exists(&history_id);
        if is_host && !has_history {
            // Starts with a byte that is invalid UTF-8, so that it is stored as bytes.
            let mut id = vec![0xFF];
            id.extend(
                repeat_with(|| format!("{:02x}", rand::rng().random::<u8>()))
                    .take(16)
                    .collect::<String>()
                    .bytes(),
            );
            files.put(&history_id, Some(document::Content::Bytes(id)));
        }
        let joining = if !is_host && starts_or_continues_first_join(base_dir, has_history) {
            Joining::Yes
        } else {
            Joining::No
        };
        Ok(Self {
            doc_message_rx,
            doc_changed_ping_tx,
            files,
            editor_connections: HashMap::default(),
            named_edits: NamedEdits::new(),
            editor_outboxes: HashMap::default(),
            stopping: None,
            peers: HashMap::default(),
            ephemeral_states: HashMap::default(),
            base_id: sandbox::pin_base_dir(base_dir),
            base_lost: false,
            app_config,
            joining,
            seen: vec![],
            rescan_at: Some(now),
            files_at: None,
            waiting: vec![],
            held: HashMap::new(),
            told_heads: vec![],
            owes_peers: false,
            #[cfg(test)]
            ahead: Duration::ZERO,
        })
    }

    #[cfg_attr(not(test), expect(clippy::unused_self))]
    fn now(&self) -> Instant {
        let now = Instant::now();
        #[cfg(test)]
        let now = now + self.ahead;
        now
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
    /// nothing more is read, written, saved or sent. Whether it stopped.
    fn stop_if_base_is_gone(&mut self) -> bool {
        if !self.base_lost && self.base_is_gone() {
            self.base_lost = true;
            // Nobody is left to answer them.
            self.waiting.clear();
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

    /// Everything the actor does: takes a message in (`None`: it is `wake_at`), then does what
    /// follows from the document, the files and the time.
    fn handle_message(&mut self, message: Option<DocMessage>) {
        if self.stop_if_base_is_gone() {
            return;
        }
        if let Some(message) = message {
            self.handle_checked_message(message);
        }
        self.forward_changes();
        self.disconnect_stuck_editors();
        let is_recent = |at| self.now() < at + MAX_BEHIND;
        // Otherwise each message costs a look and a write.
        let has_next = !self.doc_message_rx.is_empty() && self.files_at.is_some_and(is_recent);
        if has_next || self.has_many_files_due() {
            // An editor needs its answer sooner. Otherwise 1 save has the edit and what follows for
            // the file.
            self.hand_over();
            self.tell_peers();
        }
        // Also after the document was saved, the directory may be gone, and what is there another.
        if self.stop_if_base_is_gone() {
            return;
        }
        if has_next {
            return;
        }
        self.reconcile();
        if self.joining == Joining::CaughtUp && !self.files.is_waiting() {
            self.finish_joining();
            self.reconcile();
        }
        self.answer_requests();
        self.handle_held();
        self.hand_over();
        self.tell_peers();
        self.peers.retain(|_, outbox| outbox.is_connected());
    }

    fn has_many_files_due(&self) -> bool {
        const FEW: usize = 10;
        self.rescan_at.is_some() || self.seen.len() + self.files.n_waiting() > FEW
    }

    /// When to call `handle_message` if no message comes until then.
    fn wake_at(&self) -> Option<Instant> {
        if self.base_lost {
            return None;
        }
        let rescan_at = self.rescan_at.filter(|_| !self.files.is_paused());
        let limits = self.waiting.iter().map(|(_, until)| *until);
        let held = self.held.values().map(|(_, until, _)| *until);
        let limits = limits.chain(held).chain(rescan_at);
        limits.chain(self.files.wake_at()).min()
    }

    /// Merges what other programs wrote, and writes what the document has. What failed was told to
    /// the user, and `wake_at` knows when it is tried again.
    fn reconcile(&mut self) {
        let now = self.now();
        if !self.files.is_paused() && self.rescan_at.is_some_and(|at| at <= now) {
            let timer = perf::timer("scan.enumerate");
            let (paths, is_whole) = sandbox::enumerate_files(&self.app_config);
            timer.done(&[("files", paths.len() as u64)]);
            self.rescan_at = (!is_whole).then_some(now + RELIST);
            for path in paths {
                self.saw(&path);
            }
            self.files.look_at_all();
        }
        let seen = std::mem::take(&mut self.seen);
        let timer = perf::timer("files.reconcile");
        let result = (self.files).reconcile(now, seen, self.joining != Joining::No);
        timer.done(&[("failed", u64::from(result.is_err()))]);
        self.files_at = Some(self.now());
        self.forward_changes();
    }

    /// Something was at this path, or is.
    fn saw(&mut self, path: &Path) {
        match RelativePath::try_from_path(&self.app_config.base_dir, path) {
            Ok(path) if !git_forward::excluded(&path) => self.seen.push(path),
            Ok(_) => {}
            Err(_) => debug!(
                "Ignoring '{}', which is not a path in the shared directory.",
                path.display()
            ),
        }
    }

    /// Looks at all files at the next `reconcile`.
    fn rescan(&mut self) {
        self.rescan_at = Some(self.now());
    }

    fn handle_checked_message(&mut self, message: DocMessage) {
        debug!("Handling doc message: {message:?}");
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
                let path = RelativePath::new(TEST_FILE_PATH);
                let delta = self.random_delta();
                (self.files.edit(&path, &delta, None)).expect("the edit was made for this text");
                let message = ComponentMessage::Edit {
                    file_path: path,
                    delta,
                };
                self.broadcast_to_editors(None, &message);
            }
            DocMessage::FromEditor(editor_id, message) => self.take_from_editor(editor_id, message),
            DocMessage::ToEditor(editor_id, message) => {
                self.put_for_editor(editor_id, message);
            }
            DocMessage::FromWatcher(event) => self.saw(&event.file_path),
            DocMessage::RescanFiles => self.rescan(),
            DocMessage::GitHeads { response_tx } => {
                self.rescan();
                self.wait_with(Request::GitHeads(response_tx));
            }
            DocMessage::GitReady { heads, response_tx } => {
                if self.files.doc().has_changes(&heads) {
                    self.wait_with(Request::GitReady(response_tx));
                } else {
                    let _ = response_tx.send(Ok(false));
                }
            }
            DocMessage::GitStarted {
                heads,
                defer,
                response_tx,
            } => {
                if self.files.doc().has_changes(&heads) {
                    self.wait_with(Request::GitStarted { defer, response_tx });
                } else {
                    let _ = response_tx.send(Ok(false));
                }
            }
            DocMessage::GitFinished { response_tx } => {
                if self.files.is_paused() {
                    self.files.resume();
                    self.rescan();
                    self.wait_with(Request::GitFinished(response_tx));
                } else {
                    let _ = response_tx.send(Ok(()));
                }
            }
            DocMessage::HistoryId { response_tx } => {
                let _ = response_tx.send((self.files.doc().history_id(), self.has_files()));
            }
            DocMessage::ReceiveSyncMessage {
                message,
                state: mut peer_state,
                response_tx,
            } => {
                let timer = perf::timer("sync.apply");
                if let Err(error) = self.files.receive(message, &mut peer_state) {
                    // It must not crash us.
                    error!("Ignoring a sync message that the document refuses: {error:#}");
                }
                timer.done(&[]);
                let has_all = |heads: &Vec<_>| self.files.doc().has_changes(heads);
                if self.joining == Joining::Yes
                    && self
                        .current_file_content(&RelativePath::new(HISTORY_ID))
                        .is_some()
                    && peer_state.their_heads.as_ref().is_some_and(has_all)
                {
                    self.joining = Joining::CaughtUp;
                }
                if response_tx.send(peer_state).is_err() {
                    warn!("Failed to send peer state in response to ReceiveSyncMessage.");
                }
                // Also if nothing changed: the peer may wait for an answer.
                let _ = self.doc_changed_ping_tx.send(());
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
                let (mut message, mut cursors) = (None, vec![]);
                // What a crash could still undo, a peer must not have.
                if let Ok(mut saved) = self.files.saved() {
                    message = saved.message(&mut peer_state);
                    // A cursor waits until the text it stands in is on the way: Automerge may need
                    // several messages for it. Otherwise the peer draws it in the older text, where
                    // it stays until its owner moves it again.
                    if let Some(outbox) = self.peers.get_mut(&peer_id)
                        && !outbox.is_empty()
                        && saved.all_sent(&peer_state)
                    {
                        cursors = outbox.take();
                    }
                } else {
                    self.owes_peers = true;
                }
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
                self.stopping = Some(stopped);
                let ids: Vec<EditorId> = self.editor_connections.keys().copied().collect();
                for id in ids {
                    self.close_editor(id);
                }
            }
        }
    }

    /// Whether anything is shared.
    fn has_files(&self) -> bool {
        let files = self.files.doc().files();
        files.iter().any(|path| !git_forward::excluded(path))
    }

    fn take_from_editor(&mut self, editor_id: EditorId, message: IncomingMessage) {
        if let Some((.., held)) = self.held.get_mut(&editor_id) {
            held.push(message);
        } else if let Some(path) = self.lagging_file_of(&message) {
            let until = self.now() + MAX_WAIT;
            self.held.insert(editor_id, (path, until, vec![message]));
        } else {
            self.handle_message_from_editor(editor_id, message);
        }
    }

    /// The file that `message` opens, if the document does not yet have what it holds: an answer
    /// from such a document would delete what was typed into the file, and insert it again only
    /// after what is typed next.
    fn lagging_file_of(&mut self, message: &IncomingMessage) -> Option<RelativePath> {
        let (IncomingMessage::Request { payload, .. } | IncomingMessage::Notification { payload }) =
            message;
        let EditorProtocolMessageFromEditor::Open { uri, .. } = payload else {
            return None;
        };
        let path = self.path_of_uri(uri)?;
        if self.files.is_paused() || !self.files.doc().file_exists(&path) {
            return None;
        }
        // The watcher may not have told yet.
        self.seen.push(path.clone());
        self.reconcile();
        matches!(self.files.is_settled(&path), Ok(false)).then_some(path)
    }

    /// Handles what was held for files that count now, cannot be read, or took too long.
    fn handle_held(&mut self) {
        let now = self.now();
        let ready: Vec<EditorId> = (self.held.iter())
            .filter(|(_, (path, until, _))| {
                *until <= now || !matches!(self.files.is_settled(path), Ok(false))
            })
            .map(|(editor_id, _)| *editor_id)
            .collect();
        for editor_id in ready {
            let (.., messages) = self.held.remove(&editor_id).expect("it was found");
            for message in messages {
                self.handle_message_from_editor(editor_id, message);
            }
        }
        self.forward_changes();
    }

    fn close_editor(&mut self, editor_id: EditorId) {
        self.editor_connections.remove(&editor_id);
        self.held.remove(&editor_id);

        let cursor_id = self.cursor_id(editor_id);
        debug!("Deleting cursor {cursor_id}.");
        self.maybe_delete_cursor_position(&cursor_id);
    }

    /// The only place that disconnects an editor, so that it stays connected while a message is
    /// handled.
    fn disconnect_stuck_editors(&mut self) {
        let max_bytes = self
            .app_config
            .max_waiting_bytes
            .unwrap_or(MAX_WAITING_BYTES);
        while let Some(id) = self
            .editor_connections
            .keys()
            .copied()
            .find(|id| self.editor_outboxes[id].is_stuck(max_bytes))
        {
            warn!("Editor #{id} does not read what it is sent. Disconnecting it.");
            self.close_editor(id);
        }
    }

    /// Gives each editor that can take it what waits for it, after saving what that follows from.
    fn hand_over(&mut self) {
        if self.editor_outboxes.values().any(EditorOutbox::has_taker) {
            let timer = perf::timer("persist");
            let saved = self.files.saved().ok();
            timer.done(&[("failed", u64::from(saved.is_none()))]);
            for outbox in self.editor_outboxes.values_mut() {
                outbox.hand_over(saved.as_ref());
            }
        }
        self.editor_outboxes
            .retain(|id, outbox| self.editor_connections.contains_key(id) || !outbox.is_written());
    }

    /// Lets the peers ask for what was saved since they were told last.
    fn tell_peers(&mut self) {
        let heads = self.files.saved_heads();
        if self.told_heads != heads || (self.owes_peers && !self.files.is_save_failing()) {
            self.told_heads = heads.to_vec();
            self.owes_peers = false;
            let _ = self.doc_changed_ping_tx.send(());
        }
    }

    fn wait_with(&mut self, request: Request) {
        self.waiting.push((request, self.now() + MAX_WAIT));
    }

    fn answer_requests(&mut self) {
        let now = self.now();
        for (request, until) in std::mem::take(&mut self.waiting) {
            if let Some(request) = self.answer(request, until <= now) {
                self.waiting.push((request, until));
            }
        }
    }

    /// Answers the request, or gives it back if it has to wait; not if it `is_late`.
    fn answer(&mut self, request: Request, is_late: bool) -> Option<Request> {
        let is_paused = self.files.is_paused();
        let must_wait = !is_late && !is_paused && self.files.is_waiting();
        match request {
            Request::Save(editor_id, id, path) => {
                let result = if is_paused {
                    Err("Git is running; retry saving when the command finishes".into())
                } else {
                    match self.files.is_settled(&path) {
                        Ok(false) if !is_late => return Some(Request::Save(editor_id, id, path)),
                        Ok(false) => Err("Another program writes this file all the time".into()),
                        Ok(true) => match self.current_file_content(&path) {
                            Some(document::Content::String(_)) => Ok(()),
                            Some(document::Content::Bytes(_)) => Err(
                                "The shared file is no longer UTF-8 text; reopen it before saving"
                                    .into(),
                            ),
                            None => Err("The shared file was deleted".into()),
                        },
                        Err(error) => Err(format!("Could not save shared file: {error:#}")),
                    }
                };
                self.answer_save(editor_id, id, result);
            }
            Request::GitHeads(response_tx) if must_wait => {
                return Some(Request::GitHeads(response_tx));
            }
            Request::GitHeads(response_tx) => {
                let _ = response_tx.send(self.files.saved_heads().to_vec());
            }
            Request::GitReady(response_tx) if must_wait => {
                return Some(Request::GitReady(response_tx));
            }
            Request::GitReady(response_tx) => {
                let _ = response_tx.send(self.open_files_are_written().map(|()| true));
            }
            Request::GitStarted { defer, response_tx } if must_wait => {
                return Some(Request::GitStarted { defer, response_tx });
            }
            Request::GitStarted { response_tx, .. } if is_paused => {
                let _ = response_tx.send(Ok(false));
            }
            Request::GitStarted { defer, response_tx } => {
                let result = self.open_files_are_written().map(|()| true);
                // A command that only reads the files (a diff in a pager can stay open for hours)
                // must not hold back file writes, rescans and other people's commands. Whoever
                // gave up asking runs no command, and nobody would tell of its end.
                if result.is_ok() == response_tx.send(result).is_ok() && defer {
                    self.files.pause();
                }
            }
            Request::GitFinished(response_tx) if must_wait => {
                return Some(Request::GitFinished(response_tx));
            }
            Request::GitFinished(response_tx) => {
                let _ = response_tx.send(self.open_files_are_written());
            }
        }
        None
    }

    fn answer_save(&mut self, editor_id: EditorId, id: JSONRPCId, result: Result<(), String>) {
        if !self.editor_connections.contains_key(&editor_id) {
            return;
        }
        let is_save_failing = self.files.is_save_failing();
        let response = OutgoingMessage::Response(match result {
            Ok(()) => JSONRPCResponse::RequestSuccess {
                id,
                result: "success".into(),
            },
            Err(message) => JSONRPCResponse::RequestError {
                id: Some(id),
                error: refusal(message),
            },
        });
        let outbox = self.editor_outbox(editor_id);
        if is_save_failing {
            outbox.put_at_once(response);
        } else {
            outbox.put(response);
        }
    }

    /// Git must not read or commit an old text of a file that somebody edits here. Other files
    /// may fail for long, such as one in a directory without permission to write.
    fn open_files_are_written(&self) -> Result<()> {
        for (path, failure) in self.files.failures() {
            let mut editors = self.editor_connections.values();
            anyhow::ensure!(!editors.any(|editor| editor.owns(path)), "{failure}");
        }
        Ok(())
    }

    /// Tells the editors what peers and other programs changed, in the order in which the document
    /// got it. Must come before anything else changes the document or an editor's message is
    /// handled: the texts of `ot.rs` are those of the document then.
    fn forward_changes(&mut self) {
        for change in self.files.changes() {
            match change {
                Change::Outside(path, Outside::Edited(delta)) => self.broadcast_to_editors(
                    None,
                    &ComponentMessage::Edit {
                        file_path: path,
                        delta,
                    },
                ),
                Change::Outside(path, Outside::Made(text)) => self.fill_editors(&path, &text, None),
                Change::Outside(path, Outside::Removed) => self.empty_editors(&path),
                Change::Outside(path, Outside::MadeBytes) => self.invalidate_editor_file(&path),
                Change::Peer { patches, copies } => {
                    for effect in PatchEffect::from_crdt_patches(&patches) {
                        match effect {
                            PatchEffect::FileChange(FileTextDelta { file_path, delta }) => self
                                .broadcast_to_editors(
                                    None,
                                    &ComponentMessage::Edit { file_path, delta },
                                ),
                            // If it is there again, its text follows.
                            PatchEffect::FileRemoval(path) => self.empty_editors(&path),
                            PatchEffect::FileBytes(path, _) => self.invalidate_editor_file(&path),
                            PatchEffect::NoEffect => {}
                        }
                    }
                    for path in copies {
                        if let Some(text) = self.shared_text(&path).map(str::to_string) {
                            self.fill_editors(&path, &text, None);
                        }
                    }
                }
            }
        }
        #[cfg(test)]
        self.assert_editors_have_the_texts();
    }

    #[cfg(test)]
    fn assert_editors_have_the_texts(&self) {
        for path in self.files.doc().files() {
            for editor in self.editor_connections.values() {
                if let Some(text) = editor.server_text(&path) {
                    assert_eq!(Some(text), self.shared_text(&path), "{path} in an editor");
                }
            }
        }
    }

    /// The file is gone: its text goes from the editors that have it open, too. The file stays gone
    /// until one of them types or saves.
    fn empty_editors(&mut self, path: &RelativePath) {
        for (id, text) in self.texts_in_editors(path) {
            let mut delta = TextDelta::default();
            delta.delete(text.chars().count());
            self.edit_in_editor(id, path, delta);
        }
    }

    /// The file is there anew: editors that had it open while it was gone get its text.
    fn fill_editors(&mut self, path: &RelativePath, text: &str, except: Option<EditorId>) {
        for (id, _) in self.texts_in_editors(path) {
            if Some(id) != except {
                let mut delta = TextDelta::default();
                delta.insert(text);
                self.edit_in_editor(id, path, delta);
            }
        }
    }

    fn texts_in_editors(&self, path: &RelativePath) -> Vec<(EditorId, String)> {
        let texts = self.editor_connections.iter();
        texts
            .filter_map(|(id, editor)| Some((*id, editor.server_text(path)?.to_string())))
            .collect()
    }

    fn edit_in_editor(&mut self, id: EditorId, path: &RelativePath, delta: TextDelta) {
        let message = ComponentMessage::Edit {
            file_path: path.clone(),
            delta,
        };
        self.send_to_editor(id, &message);
    }

    /// Returns the messages to send back to the editor which made the request.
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
        self.check_edit_name(editor_id, message)?;
        // First, convert the editor message into a component message (+ transformed edits from the
        // OT server).
        let may_create = !self.files.is_paused();
        let (inside_message, mut messages_to_editor) = self
            .editor_connections
            .get_mut(&editor_id)
            .expect("Could not get editor connection")
            .message_from_editor(may_create, message)?;

        match &inside_message {
            ComponentMessage::Open { file_path, content } => {
                if let EditorProtocolMessageFromEditor::Open {
                    session: Some(session),
                    ..
                } = message
                {
                    let forgotten =
                        (self.named_edits).opened(session, file_path.clone(), editor_id);
                    self.forget_sessions(forgotten);
                    self.files.begin_session(session);
                }
                let is_named = matches!(
                    message,
                    EditorProtocolMessageFromEditor::Open {
                        session: Some(_),
                        ..
                    }
                );
                let version = match message {
                    EditorProtocolMessageFromEditor::Open { version, .. } => version.as_ref(),
                    _ => None,
                };
                let opened = self.open_in_editor(editor_id, file_path, content, is_named, version);
                messages_to_editor.extend(opened);
            }
            ComponentMessage::Close { file_path } => {
                let forgotten = self.named_edits.closed(file_path, editor_id);
                self.forget_sessions(forgotten);
                // `agent-edit` ends with the answer, and whoever called it reads the file.
                if self.files.needs_look(file_path) {
                    self.reconcile();
                }
            }
            ComponentMessage::Edit { file_path, delta } => {
                let name = match message {
                    EditorProtocolMessageFromEditor::Edit {
                        session: Some(session),
                        n: Some(n),
                        ..
                    } => Some((session.as_str(), *n)),
                    _ => None,
                };
                if !self.files.doc().file_exists(file_path) {
                    // It was deleted while it was open here.
                    let empty = document::Content::String(String::new());
                    self.files.put(file_path, Some(empty));
                }
                if let Err(error) = self.files.edit(file_path, delta, name) {
                    // As after any refused edit, the editor has to open the file again.
                    if let Some(connection) = self.editor_connections.get_mut(&editor_id) {
                        connection.invalidate_file(file_path);
                    }
                    return Err(refusal(format!("{error:#}")));
                }
                self.broadcast_to_editors(Some(editor_id), &inside_message);
            }
            ComponentMessage::Cursor {
                cursor_id,
                cursor_state,
            } => self.move_cursor(Some(editor_id), cursor_id, cursor_state),
        }
        if let ComponentMessage::Open { file_path, .. } | ComponentMessage::Edit { file_path, .. } =
            &inside_message
        {
            self.note_sent(editor_id, file_path, &messages_to_editor);
        }
        Ok(messages_to_editor)
    }

    /// The document's text wins over the one that the editor sent; the editor gets the difference.
    fn open_in_editor(
        &mut self,
        editor_id: EditorId,
        path: &RelativePath,
        content: &str,
        // Whether edits made from `content` before the difference arrives may follow.
        is_named: bool,
        version: Option<&Version>,
    ) -> Vec<EditorProtocolMessageToEditor> {
        if self.shared_text(path).is_none() {
            self.files.open_text(path, content);
            self.fill_editors(path, content, Some(editor_id));
            return vec![];
        }
        // What the editor's text came from is known: nothing has to be guessed.
        let known = version.and_then(|version| self.files.since_version(path, content, version));
        if let Some(deltas) = known {
            let mut messages = vec![];
            for delta in deltas {
                let file_path = path.clone();
                let update = ComponentMessage::Edit { file_path, delta };
                messages.extend(self.process_in_editor(editor_id, &update));
            }
            return messages;
        }
        let shared = self.shared_text(path).expect("it was there");
        if content == shared {
            return vec![];
        }
        let diff = if is_named {
            crate::types::kept_diff
        } else {
            crate::types::checked_diff
        };
        let chunks = diff(content, shared);
        let update = ComponentMessage::Edit {
            file_path: path.clone(),
            delta: chunks.into(),
        };
        self.process_in_editor(editor_id, &update)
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
            } => (self.named_edits).may_open(session, self.files.knows_session(session)),
            EditorProtocolMessageFromEditor::Edit {
                uri, session, n, ..
            } => match (session, n, self.path_of_uri(uri)) {
                (None, None, _) => true,
                (Some(session), Some(n), Some(path)) => {
                    let last = self.files.applied(session);
                    let fits = (self.named_edits).may_edit(session, *n, last, &path, editor_id);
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
        Err(refusal(
            "This is not the next message of its session; open the file again",
        ))
    }

    fn forget_sessions(&mut self, sessions: Forgotten) {
        for session in sessions {
            self.files.forget_session(&session);
        }
    }

    /// The answer waits for the save that holds the edits it tells of, as all in the outbox do.
    fn answer_applied(
        &mut self,
        editor_id: EditorId,
        id: JSONRPCId,
        uri: &str,
        session: &str,
        with_version: bool,
    ) {
        let response = match self.path_of_uri(uri) {
            Some(path) => {
                let forgotten = self.named_edits.asked(session, path, editor_id);
                self.forget_sessions(forgotten);
                self.files.bar_session(session);
                JSONRPCResponse::RequestSuccess {
                    id,
                    result: if with_version {
                        self.files.answer(session)
                    } else {
                        serde_json::json!({ "n": self.files.applied(session) })
                    },
                }
            }
            None => JSONRPCResponse::RequestError {
                id: Some(id),
                error: refusal("This file is not in the shared directory"),
            },
        };
        self.editor_outbox(editor_id)
            .put(OutgoingMessage::Response(response));
    }

    /// The daemon writes the files, and has mostly done so already: the answer says that it has.
    fn save_for_editor(&mut self, editor_id: EditorId, id: JSONRPCId, uri: &str) {
        let is_open = |path: &RelativePath| self.editor_connections[&editor_id].owns(path);
        let Some(path) = self.path_of_uri(uri).filter(is_open) else {
            return self.answer_save(
                editor_id,
                id,
                Err("File is not shared by this editor".into()),
            );
        };
        // A save by the user is a retry too.
        if let Err(error) = self.files.saved() {
            let message = format!("Could not save shared file: {error:#}");
            return self.answer_save(editor_id, id, Err(message));
        }
        if !self.files.doc().file_exists(&path) {
            // It was deleted while it was open here.
            let empty = document::Content::String(String::new());
            self.files.put(&path, Some(empty));
        }
        self.seen.push(path.clone());
        self.wait_with(Request::Save(editor_id, id, path));
    }

    #[must_use]
    fn cursor_id(&self, editor_id: EditorId) -> String {
        self.files.doc().actor_id() + "-" + editor_id.to_string().as_str()
    }

    fn handle_message_from_editor(&mut self, editor_id: EditorId, message: IncomingMessage) {
        // An editor that was disconnected may have sent more before it noticed. Nothing of that is
        // applied or answered, so VS Code and Neovim send it again when they reconnect; Emacs keeps
        // it in the buffer and tells the user.
        if !self.editor_connections.contains_key(&editor_id) {
            debug!("Ignoring message from removed editor #{editor_id}.");
            return;
        }
        let (id, payload) = match message {
            IncomingMessage::Request { id, payload } => (id, payload),
            IncomingMessage::Notification { payload } => {
                // A question without an `id` cannot be answered.
                if !matches!(
                    payload,
                    EditorProtocolMessageFromEditor::Applied { .. }
                        | EditorProtocolMessageFromEditor::Save { .. }
                ) {
                    let _ = self.react_to_message_from_editor(editor_id, &payload);
                }
                return;
            }
        };
        match &payload {
            EditorProtocolMessageFromEditor::Applied {
                uri,
                session,
                version,
            } => {
                return self.answer_applied(editor_id, id, uri, session, *version);
            }
            EditorProtocolMessageFromEditor::Save { uri } => {
                return self.save_for_editor(editor_id, id, uri);
            }
            _ => {}
        }
        match self.react_to_message_from_editor(editor_id, &payload) {
            Err(error) => {
                error!("Error for JSON-RPC request: {:?}", error);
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
                let response =
                    OutgoingMessage::Response(JSONRPCResponse::RequestSuccess { id, result });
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

    /// The document has everything the peer had when it last wrote, and the files here that
    /// differed made way: from now on the files of the directory are shared.
    fn finish_joining(&mut self) {
        self.joining = Joining::No;
        // The marker goes only once the saved document holds the sharer's files. If it stays, a
        // restart waits for the sharer again before it shares the files here.
        if self.files.saved().is_ok() {
            let base_dir = &self.app_config.base_dir;
            if let Err(error) = sandbox::remove_file(base_dir, &base_dir.join(JOINING_MARKER)) {
                debug!("Could not remove the note that this directory is joining: {error:#}");
            }
        }
        self.rescan();
    }

    /// Binary replacements invalidate text operations until the editor reopens the file.
    fn invalidate_editor_file(&mut self, path: &RelativePath) {
        for connection in self.editor_connections.values_mut() {
            connection.invalidate_file(path);
        }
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

    fn current_file_content(&self, file_path: &RelativePath) -> Option<&document::Content> {
        self.files.doc().current_file_content(file_path)
    }

    fn shared_text(&self, file_path: &RelativePath) -> Option<&str> {
        match self.current_file_content(file_path)? {
            document::Content::String(text) => Some(text),
            document::Content::Bytes(_) => None,
        }
    }

    fn move_cursor(
        &mut self,
        from_editor: Option<EditorId>,
        cursor_id: &CursorId,
        cursor_state: &CursorState,
    ) {
        let last = self.ephemeral_states.get(cursor_id);
        let cursor = EphemeralMessage {
            cursor_id: cursor_id.clone(),
            sequence_number: last.map_or(0, |last| last.sequence_number + 1),
            cursor_state: cursor_state.clone(),
        };
        self.put_for_peers(&cursor);
        self.ephemeral_states.insert(cursor_id.clone(), cursor);
        self.broadcast_to_editors(
            from_editor,
            &ComponentMessage::Cursor {
                cursor_id: cursor_id.clone(),
                cursor_state: cursor_state.clone(),
            },
        );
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
        message: &ComponentMessage,
    ) -> Vec<EditorProtocolMessageToEditor> {
        self.editor_connections
            .get_mut(&editor_id)
            .map(|connection| connection.message_from_inside(message))
            .unwrap_or_default()
    }

    fn send_to_editor(&mut self, editor_id: EditorId, message: &ComponentMessage) {
        let messages = self.process_in_editor(editor_id, message);
        if let ComponentMessage::Edit { file_path, .. } = message {
            self.note_sent(editor_id, file_path, &messages);
        }
        for message_to_editor in messages {
            self.put_for_editor(editor_id, OutgoingMessage::Notification(message_to_editor));
        }
    }

    /// Saves with the editor's session which version of the document its text of the file is
    /// once it got `messages`: for its next `open`, should this daemon or its client end.
    fn note_sent(
        &mut self,
        editor_id: EditorId,
        path: &RelativePath,
        messages: &[EditorProtocolMessageToEditor],
    ) {
        let Some(session) = self.named_edits.session_of(path, editor_id) else {
            return;
        };
        let connection = self.editor_connections.get(&editor_id);
        let text = connection.and_then(|connection| connection.server_text(path));
        // Not yet, while a change from a peer comes in several parts.
        let is_current = text.is_some() && text == self.shared_text(path);
        let deltas = messages.iter().filter_map(|message| match message {
            EditorProtocolMessageToEditor::Edit { delta, .. } => Some(delta.clone()),
            EditorProtocolMessageToEditor::Cursor { .. } => None,
        });
        self.files.sent(&session, is_current, deltas);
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
        // Empty ranges clear the cursor. Peers reject an empty path during decoding.
        let cleared = CursorState {
            name: None,
            file_path: previous.cursor_state.file_path.clone(),
            ranges: vec![],
        };
        self.move_cursor(None, cursor_id, &cleared);

        self.ephemeral_states.remove(cursor_id);
    }

    async fn run(&mut self) {
        let until = self.now() + MAX_WAIT;
        let is_first_share = !self.has_files() && self.joining == Joining::No;
        self.handle_message(None);
        // Whoever asks gets the files, not an empty document that they are about to come to.
        while is_first_share
            && self.files.is_waiting()
            && self.now() < until
            && let Some(at) = self.wake_at()
        {
            sleep_until(at.into()).await;
            self.handle_message(None);
        }
        while self.stopping.is_none() || !self.editor_outboxes.is_empty() {
            let wake_at = self.wake_at();
            tokio::select! {
                message = self.doc_message_rx.recv() => {
                    let Some(message) = message else { break };
                    let kind = message.kind();
                    let queued = self.doc_message_rx.len() as u64;
                    let timer = perf::timer(kind);
                    self.handle_message(Some(message));
                    timer.done(&[("queued", queued)]);
                }
                () = sleep_until(wake_at.unwrap_or(until).into()), if wake_at.is_some() => {
                    self.handle_message(None);
                }
            }
        }
        if self.stopping.is_some() && !self.stop_if_base_is_gone() {
            self.reconcile();
        }
        if self.stopping.is_some() && !self.base_lost {
            // Failures are told and tried again elsewhere; here is no later.
            let _ = self.files.sync_all();
        }
        debug!("The document's task ends (probably shutting down).");
    }
}

/// Whether this daemon, which is not the sharer, starts a join of a directory that has not
/// joined before, or goes on with one that was stopped before it got the sharer's files. A
/// document without a sharer's history (none saved, or the saved one unreadable) has not
/// joined.
fn starts_or_continues_first_join(base_dir: &Path, has_history: bool) -> bool {
    let marker = base_dir.join(JOINING_MARKER);
    if has_history && !sandbox::exists(base_dir, &marker).unwrap_or(false) {
        return false;
    }
    if let Err(error) = sandbox::write_file(base_dir, &marker, b"") {
        warn!("Could not note that this directory is joining: {error:#}");
    }
    true
}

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
    /// Starts the document's task. `init`: without what was saved before.
    ///
    /// # Errors
    ///
    /// When another daemon has this directory, or what is saved here cannot be read.
    pub fn new(app_config: &AppConfig, init: bool, is_host: bool) -> Result<Self> {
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
        )?;
        timer.done(&[("files", actor.files.doc().files().len() as u64)]);

        let git = git_forward::GitHandle::with_policy(app_config.git_identities.clone());
        tokio::spawn(async move { actor.run().await });

        Ok(Self {
            doc_message_tx,
            doc_changed_ping_tx,
            git,
            is_host,
            base_dir: app_config.base_dir.clone(),
            next_id: Arc::default(),
        })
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
    pub async fn new(app_config: AppConfig, init: bool) -> Result<Self> {
        let is_host = app_config.is_host();

        // Before anything is read: without it nothing can tell a directory put in its place.
        sandbox::pin_base_dir(&app_config.base_dir).with_context(|| {
            format!(
                "TeamTypeV does not start, because it cannot open the directory '{}'. Check that it exists and that you may read it",
                app_config.base_dir.display()
            )
        })?;

        let timer = perf::timer("daemon.document_actor");
        let document_handle = DocumentActorHandle::new(&app_config, init, is_host)?;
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
                            debounce_timer.as_mut().reset(tokio::time::Instant::now() + debounce_duration);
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

                        debounce_timer.as_mut().reset(tokio::time::Instant::now() + debounce_duration);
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

#[cfg(test)]
#[path = "daemon_tests.rs"]
mod tests;
