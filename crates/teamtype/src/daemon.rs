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

use anyhow::Result;
use automerge::ChangeHash;
use automerge::{
    Patch,
    sync::{Message as AutomergeSyncMessage, State as SyncState},
};
use docstr::docstr;
use futures::SinkExt;
use rand::RngExt;
use tokio::sync::broadcast::error::RecvError;
use tokio::{
    sync::{broadcast, mpsc, oneshot},
    time::sleep,
    time::{Duration, Instant},
};
use tracing::{debug, error, info, warn};

use crate::config::{self, AppConfig};
use crate::document::{self, Document};
use crate::editor::{self, EditorId, EditorWriter};
use crate::editor_connection::EditorConnection;
use crate::editor_protocol::{
    EditorProtocolMessageError, EditorProtocolMessageFromEditor, EditorProtocolMessageToEditor,
    IncomingMessage, JSONRPCResponse, OutgoingMessage,
};
use crate::git_forward;
use crate::path::{AbsolutePath, RelativePath};
use crate::peer;
use crate::sandbox;
use crate::types::{
    ComponentMessage, CursorId, CursorState, EphemeralMessage, FileTextDelta, PatchEffect,
    TextDelta,
};
use crate::watcher::WatcherEvent;
use crate::watcher::{Watcher, WatcherEventType};
use crate::wormhole::put_secret_address_into_wormhole;

// 🧑 "make it work for three or more people reliably"
/// One failed address lookup must not end a join: a live three-daemon trial lost a joiner that way.
const INITIAL_CONNECT_ATTEMPTS: usize = 5;
/// Identifies the sharer's history; set when the sharer starts a new one.
const HISTORY_ID: &str = ".teamtype/history";
const INITIAL_CONNECT_RETRY_DELAY: Duration = Duration::from_secs(2);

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
    RescanFiles,
    GitHeads {
        response_tx: oneshot::Sender<Vec<ChangeHash>>,
    },
    GitReady {
        heads: Vec<ChangeHash>,
        response_tx: oneshot::Sender<Result<bool>>,
    },
    GitFinished {
        response_tx: oneshot::Sender<()>,
    },
    /// This document's history ID, and whether it has any files.
    HistoryId {
        response_tx: oneshot::Sender<(Option<String>, bool)>,
    },
    Persist,
    RandomEdit,
    ReceiveSyncMessage {
        message: AutomergeSyncMessage,
        state: SyncState,
        response_tx: oneshot::Sender<SyncState>,
    },
    GenerateSyncMessage {
        state: SyncState,
        response_tx: oneshot::Sender<(SyncState, Option<AutomergeSyncMessage>)>,
    },
    NewEditorConnection(EditorId, EditorWriter),
    CloseEditorConnection(EditorId),
    ReceiveEphemeral(EphemeralMessage),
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
            Self::GitFinished { .. } => "GitFinished".to_string(),
            Self::HistoryId { .. } => "HistoryId".to_string(),
            Self::Persist => "Persist".to_string(),
            Self::RandomEdit => "RandomEdit".to_string(),
            Self::ReceiveSyncMessage { .. } => "ReceiveSyncMessage".to_string(),
            Self::GenerateSyncMessage { .. } => "GenerateSyncMessage".to_string(),
            Self::NewEditorConnection(id, _) => format!("NewEditorConnection({id})"),
            Self::CloseEditorConnection(id) => format!("CloseEditorConnection({id})"),
            Self::ReceiveEphemeral(m) => format!("ReceiveEphemeral({m:?})"),
        };
        write!(f, "{repr}")
    }
}

type DocMessageSender = mpsc::Sender<DocMessage>;
type DocChangedSender = broadcast::Sender<()>;
type DocChangedReceiver = broadcast::Receiver<()>;
type EphemeralMessageSender = broadcast::Sender<EphemeralMessage>;
type EphemeralMessageReceiver = broadcast::Receiver<EphemeralMessage>;

/// This Actor is responsible for applying changes to the document asynchronously.
///
/// Any `DocMessage` that is emitted via `DocumentActorHandle` should have an effect eventually.
#[must_use]
pub struct DocumentActor {
    doc_message_rx: mpsc::Receiver<DocMessage>,
    doc_changed_ping_tx: DocChangedSender,
    ephemeral_message_tx: EphemeralMessageSender,
    editor_connections: HashMap<EditorId, (EditorConnection, EditorWriter)>,
    ephemeral_states: HashMap<CursorId, EphemeralMessage>,
    /// The Document is the main I/O managed resource of this actor.
    crdt_doc: Document,
    app_config: AppConfig,
    save_fully: bool,
    persist: bool,
    /// Files an editor has open. Kept on disk too: after a crash, files an editor saved itself may
    /// be ahead of the saved document on disk.
    files_open_in_editors: HashSet<RelativePath>,
    disk_text: HashMap<RelativePath, crate::disk::DiskText>,
    deferred_disk_messages: Vec<(RelativePath, DocMessage)>,
}

impl DocumentActor {
    fn new(
        doc_message_rx: mpsc::Receiver<DocMessage>,
        doc_changed_ping_tx: DocChangedSender,
        ephemeral_message_tx: EphemeralMessageSender,
        app_config: AppConfig,
        init: bool,
        is_host: bool,
        persist: bool,
    ) -> Self {
        // If there is a persisted version in base_dir/.teamtype/doc, load it.
        // TODO: Pull out ".teamtype" string into a constant.
        let persistence_file = app_config.base_dir.join(".teamtype/doc");
        let persistence_file_exists = sandbox::exists(&app_config.base_dir, &persistence_file)
            .expect("Could not check for the existence of the persistence file");

        let load_crdt_doc = persistence_file_exists && !init && persist;
        let crdt_doc = if load_crdt_doc {
            debug!(
                "Loading persisted CRDT document from '{}'.",
                persistence_file.display()
            );
            let bytes = sandbox::read_file(&app_config.base_dir, &persistence_file)
                .unwrap_or_else(|_| panic!("Could not read file '{}'", persistence_file.display()));
            Document::load(&bytes)
        } else {
            Document::default()
        };
        debug!("Loading CRDT document completed.");

        let mut s = Self {
            doc_message_rx,
            doc_changed_ping_tx,
            ephemeral_message_tx,
            editor_connections: HashMap::default(),
            ephemeral_states: HashMap::default(),
            app_config,
            crdt_doc,
            save_fully: true,
            persist,
            files_open_in_editors: HashSet::default(),
            disk_text: HashMap::default(),
            deferred_disk_messages: Vec::new(),
        };
        git_forward::remove_old_hook(&s.app_config.base_dir);
        for path in s.crdt_doc.files() {
            if git_forward::excluded(&path) && path != RelativePath::new(HISTORY_ID) {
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

        if persistence_file_exists && persist {
            if !init {
                s.restore_files_left_open();
            }
            s.read_current_content_from_dir(init);
        } else if is_host {
            s.read_current_content_from_dir(true);
        }

        s
    }

    #[must_use]
    fn editor_saves(&self, file_path: &RelativePath) -> bool {
        self.editor_connections
            .values()
            .any(|connection| connection.0.saves(file_path))
    }

    /// If any editor owns the file, it means that the daemon doesn't have ownership.
    #[must_use]
    fn owns(&self, file_path: &RelativePath) -> bool {
        !self
            .editor_connections
            .values()
            .any(|connection| connection.0.owns(file_path))
    }

    async fn handle_message(&mut self, message: DocMessage) {
        if let DocMessage::FromEditor(editor_id, ref incoming) = message
            && matches!(
                incoming,
                IncomingMessage::Request {
                    payload: EditorProtocolMessageFromEditor::Saved { .. },
                    ..
                } | IncomingMessage::Notification {
                    payload: EditorProtocolMessageFromEditor::Saved { .. }
                }
            )
        {
            let (IncomingMessage::Request { payload, .. }
            | IncomingMessage::Notification { payload }) = incoming;
            if let EditorProtocolMessageFromEditor::Saved { uri: saved_uri, .. } = payload {
                for (path, pending) in std::mem::take(&mut self.deferred_disk_messages) {
                    if matches!(&pending,
                        DocMessage::FromEditor(id,
                            IncomingMessage::Request { payload: EditorProtocolMessageFromEditor::Saving { uri }, .. }
                            | IncomingMessage::Notification { payload: EditorProtocolMessageFromEditor::Saving { uri } })
                            if *id == editor_id && uri == saved_uri)
                    {
                        if let DocMessage::FromEditor(id, message) = pending {
                            self.handle_message_from_editor(id, message).await;
                        }
                    } else {
                        self.deferred_disk_messages.push((path, pending));
                    }
                }
            }
            self.handle_message_from_editor(editor_id, incoming.clone())
                .await;
            self.read_open_files().await;
            return;
        }
        self.read_open_files().await;
        if let DocMessage::FromEditor(_, ref incoming) = message {
            let (IncomingMessage::Request { payload, .. }
            | IncomingMessage::Notification { payload }) = incoming;
            if let EditorProtocolMessageFromEditor::Saving { uri } = payload
                && let Ok(uri) = crate::path::FileUri::try_from(uri.clone())
                && let Ok(path) = RelativePath::try_from_absolute(
                    &self.app_config.base_dir,
                    &uri.to_absolute_path(),
                )
                && self
                    .disk_text
                    .get(&path)
                    .is_some_and(crate::disk::DiskText::settling)
            {
                self.deferred_disk_messages.push((path, message));
                return;
            }
        }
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
                let delta = self.random_delta();
                let message = ComponentMessage::Edit {
                    file_path: RelativePath::new(TEST_FILE_PATH),
                    delta,
                };
                self.process_component_message(None, &message).await;
            }
            DocMessage::FromEditor(editor_id, message) => {
                self.handle_message_from_editor(editor_id, message).await;
            }
            DocMessage::ToEditor(editor_id, message) => {
                self.send_to_editor_client(&editor_id, message).await;
            }
            DocMessage::FromWatcher(watcher_event) => {
                self.handle_watcher_event(&watcher_event);
            }
            DocMessage::RescanFiles => {
                self.read_current_content_from_dir(false);
            }
            DocMessage::GitHeads { response_tx } => {
                self.read_current_content_from_dir(false);
                let _ = response_tx.send(self.get_heads());
            }
            DocMessage::GitReady { heads, response_tx } => {
                let ready = self.crdt_doc.has_changes(&heads);
                let result = if ready {
                    self.flush_git_files().map(|()| true)
                } else {
                    Ok(false)
                };
                let _ = response_tx.send(result);
            }
            DocMessage::GitFinished { response_tx } => {
                self.read_current_content_from_dir(false);
                let _ = response_tx.send(());
            }
            DocMessage::HistoryId { response_tx } => {
                let id = match self.current_file_content(&RelativePath::new(HISTORY_ID)) {
                    Some(document::Content::Bytes(bytes)) => {
                        Some(String::from_utf8_lossy(&bytes[1..]).into_owned())
                    }
                    _ => None,
                };
                let has_files = self
                    .crdt_doc
                    .files()
                    .iter()
                    .any(|path| !git_forward::excluded(path));
                let _ = response_tx.send((id, has_files));
            }
            DocMessage::Persist => self.persist(),
            DocMessage::ReceiveSyncMessage {
                message,
                state: mut peer_state,
                response_tx,
            } => {
                let heads_before_sync_message = self.get_heads();

                let patches = self.apply_sync_message_to_doc(message, &mut peer_state);

                let patch_effects = PatchEffect::from_crdt_patches(&patches);

                let mut file_deltas = vec![];

                for patch_effect in patch_effects {
                    match patch_effect {
                        PatchEffect::FileChange(file_text_delta) => {
                            file_deltas.push(file_text_delta);
                        }
                        PatchEffect::FileRemoval(file_path) => {
                            if git_forward::excluded(&file_path) {
                                continue;
                            }
                            if self.owns(&file_path) && self.crdt_doc.file_exists(&file_path) {
                                // A peer's file of the same name replaced ours; no further
                                // patch arrives for it if it is empty.
                                self.write_file(&file_path);
                            } else if self.owns(&file_path) {
                                info!("Removing file {file_path}.");

                                sandbox::remove_file(
                                    &self.app_config.base_dir,
                                    &self.absolute_path_for_file_path(&file_path),
                                )
                                .unwrap_or_else(|err| {
                                    warn!("Failed to remove file {file_path}: {err}");
                                });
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
                                    .expect("Could not get file content at heads");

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
                        PatchEffect::FileBytes(file_path, bytes) => {
                            self.ensure_file_has_bytes(&file_path, &bytes);
                        }
                        PatchEffect::NoEffect => {}
                    }
                }

                self.write_files_changed_in_file_deltas(&file_deltas);

                for file_text_delta in &file_deltas {
                    let message = ComponentMessage::Edit {
                        file_path: file_text_delta.file_path.clone(),
                        delta: file_text_delta.delta.clone(),
                    };
                    self.broadcast_to_editors(None, &message).await;
                }

                if response_tx.send(peer_state).is_err() {
                    warn!("Failed to send peer state in response to ReceiveSyncMessage.");
                }
            }
            DocMessage::GenerateSyncMessage {
                state: mut peer_state,
                response_tx,
            } => {
                let message = self.crdt_doc.generate_sync_message(&mut peer_state);

                if response_tx.send((peer_state, message)).is_err() {
                    warn!(
                        "Failed to send peer state and sync message in response to GenerateSyncMessage."
                    );
                }
            }
            DocMessage::NewEditorConnection(id, editor_writer) => {
                let editor_connection_id = self.cursor_id(id);
                self.editor_connections.insert(
                    id,
                    (
                        EditorConnection::new(editor_connection_id, self.app_config.clone()),
                        editor_writer,
                    ),
                );

                // Send all known cursor states to editor.
                for (cursor_id, ephemeral_message) in self.ephemeral_states.clone() {
                    let message = ComponentMessage::Cursor {
                        cursor_id: cursor_id.clone(),
                        cursor_state: ephemeral_message.cursor_state.clone(),
                    };
                    self.send_to_editor(id, &message).await;
                }
            }
            DocMessage::CloseEditorConnection(editor_id) => {
                self.editor_connections.remove(&editor_id);
                self.release_files();

                let cursor_id = self.cursor_id(editor_id);
                debug!("Deleting cursor {cursor_id}.");
                self.maybe_delete_cursor_position(&cursor_id).await;
            }
            DocMessage::ReceiveEphemeral(ephemeral_message) => {
                self.react_to_ephemeral_message(ephemeral_message).await;
            }
        }
    }

    // 🧑 "make it work for three or more people reliably"
    /// Saves the document. Runs before every file write, so that a daemon killed at any moment
    /// restarts with a document at least as new as its files. With files newer than the document,
    /// the daemon shared their text again and a live trial showed duplicated lines for everyone.
    fn persist(&mut self) {
        let persistence_file = self.app_config.base_dir.join(".teamtype/doc");
        if self.save_fully {
            debug!("Persisting CRDT document fully.");
            let bytes = self.crdt_doc.save();
            sandbox::write_file(&self.app_config.base_dir, &persistence_file, &bytes)
                .unwrap_or_else(|_| {
                    panic!("Failed to persist to '{}'", persistence_file.display())
                });
            self.save_fully = false;
        } else {
            debug!("Persisting CRDT document incrementally.");
            let bytes = self.crdt_doc.save_incremental();
            sandbox::append_file(&self.app_config.base_dir, &persistence_file, &bytes)
                .unwrap_or_else(|_| {
                    panic!("Failed to persist to '{}'", persistence_file.display())
                });
        }
    }

    fn open_files_list(&self) -> PathBuf {
        self.app_config.base_dir.join(".teamtype/open-files")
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
        .unwrap_or_else(|err| panic!("Failed to save the list of open files: {err}"));
    }

    /// Writes files that no editor saves itself any more, and drops closed files from the list.
    fn release_files(&mut self) {
        let files: Vec<RelativePath> = self.files_open_in_editors.iter().cloned().collect();
        let mut changed = false;
        for file_path in &files {
            self.write_file(file_path);
            if self.owns(file_path) {
                if self
                    .disk_text
                    .get(file_path)
                    .is_some_and(|disk| !disk.blocked && !disk.is_saving())
                {
                    self.disk_text.remove(file_path);
                }
                self.files_open_in_editors.remove(file_path);
                changed = true;
            }
        }
        if changed {
            self.save_files_open_in_editors();
        }
    }

    /// After a crash, files that were open in an editor may differ from the saved document on disk,
    /// which holds what was shared. Reading them from disk instead shared their text again, which
    /// a live trial showed as duplicated lines for everyone.
    fn restore_files_left_open(&mut self) {
        let Ok(bytes) = sandbox::read_file(&self.app_config.base_dir, &self.open_files_list())
        else {
            return;
        };
        for line in String::from_utf8_lossy(&bytes).lines() {
            let file_path = RelativePath::new(line);
            if self.crdt_doc.file_exists(&file_path) {
                self.write_file(&file_path);
            }
        }
        self.save_files_open_in_editors();
    }

    fn absolute_path_for_file_path(&self, file_path: &RelativePath) -> AbsolutePath {
        AbsolutePath::from_parts(&self.app_config.base_dir, file_path)
            .expect("base_dir should be absolute")
    }

    // Returns the messages to send back to the editor which made the request.
    async fn react_to_message_from_editor(
        &mut self,
        editor_id: EditorId,
        message: &EditorProtocolMessageFromEditor,
    ) -> Result<Vec<EditorProtocolMessageToEditor>, EditorProtocolMessageError> {
        // First, convert the editor message into a component message (+ transformed edits from the
        // OT server).
        let (inside_message, mut messages_to_editor) = self
            .editor_connections
            .get_mut(&editor_id)
            .expect("Could not get editor connection")
            .0
            .message_from_editor(message)?;

        // Then, forward them to the "core", and get back component messages that should be
        // returned to the editor (because, for example, it opened a file with a not up-to-date
        // content.)
        let component_messages_to_editor = self
            .process_component_message(Some(editor_id), &inside_message)
            .await;

        // And finally, send these component messages back to the editor connection (pass them
        // through the OT server), to retrieve raw messages for the editor.
        let mut more_messages_to_editor =
            self.process_in_editor(editor_id, component_messages_to_editor);

        messages_to_editor.append(&mut more_messages_to_editor);

        Ok(messages_to_editor)
    }

    #[must_use]
    fn cursor_id(&self, editor_id: EditorId) -> String {
        self.crdt_doc.actor_id() + "-" + editor_id.to_string().as_str()
    }

    async fn handle_message_from_editor(&mut self, editor_id: EditorId, message: IncomingMessage) {
        // A failed send removes the editor while its later messages may still be queued; a live
        // trial crashed the daemon this way when a client disconnected right after its requests.
        if !self.editor_connections.contains_key(&editor_id) {
            debug!("Ignoring message from removed editor #{editor_id}.");
            return;
        }
        match message {
            IncomingMessage::Request { id, payload } => {
                let result = self.react_to_message_from_editor(editor_id, &payload).await;
                match result {
                    Err(error) => {
                        error!("Error for JSON-RPC request: {:?}", error);
                        self.send_to_editor_client(
                            &editor_id,
                            OutgoingMessage::Response(JSONRPCResponse::RequestError {
                                id: Some(id),
                                error,
                            }),
                        )
                        .await;
                    }
                    Ok(messages) => {
                        self.send_to_editor_client(
                            &editor_id,
                            OutgoingMessage::Response(JSONRPCResponse::RequestSuccess {
                                id,
                                result: if matches!(
                                    payload,
                                    EditorProtocolMessageFromEditor::Open {
                                        disk_sync: true,
                                        ..
                                    }
                                ) {
                                    "success:diskSync".into()
                                } else {
                                    "success".into()
                                },
                            }),
                        )
                        .await;
                        for message in messages {
                            self.send_to_editor_client(
                                &editor_id,
                                OutgoingMessage::Notification(message),
                            )
                            .await;
                        }
                    }
                }
            }
            IncomingMessage::Notification { payload } => {
                let _ = self.react_to_message_from_editor(editor_id, &payload).await;
            }
        }
    }

    fn handle_watcher_event(&mut self, watcher_event: &WatcherEvent) {
        let relative_file_path =
            RelativePath::try_from_path(&self.app_config.base_dir, &watcher_event.file_path)
                .expect("Watcher event should have a path within the base directory");

        if git_forward::excluded(&relative_file_path) {
            return;
        }
        if self.owns(&relative_file_path) {
            match watcher_event.event_type {
                WatcherEventType::Created | WatcherEventType::Changed => {
                    self.file_created_or_changed(&relative_file_path);
                }
                WatcherEventType::Removed => {
                    self.file_removed(&relative_file_path);
                }
            }
            self.disk_text.remove(&relative_file_path);
        }
    }

    /// Read before processing queued edits: the debounced watcher may arrive after a keystroke
    /// would otherwise write the old buffer over an outside change.
    async fn read_open_files(&mut self) {
        let paths: Vec<_> = self.disk_text.keys().cloned().collect();
        for path in paths {
            if self
                .editor_connections
                .values()
                .any(|connection| connection.0.owns(&path) && !connection.0.reconciles_disk(&path))
            {
                self.disk_text.remove(&path);
                continue;
            }
            let abs_path = self.absolute_path_for_file_path(&path);
            let stamp = crate::disk::stamp(abs_path.as_ref());
            let closed = !self.files_open_in_editors.contains(&path);
            if closed
                && stamp.is_some()
                && self.disk_text.get(&path).is_some_and(|disk| {
                    disk.blocked && disk.stamp == stamp && !disk.settling() && !disk.is_saving()
                })
            {
                self.file_created_or_changed(&path);
                self.disk_text.remove(&path);
                continue;
            }
            if closed && stamp.is_none() {
                self.file_removed(&path);
                self.disk_text.remove(&path);
                continue;
            }
            if !self
                .disk_text
                .get_mut(&path)
                .is_some_and(|disk| disk.ready(stamp))
            {
                continue;
            }
            let Ok(bytes) = sandbox::read_file(&self.app_config.base_dir, &abs_path) else {
                if let Some(disk) = self.disk_text.get_mut(&path) {
                    disk.unavailable();
                }
                continue;
            };
            let Ok(text) = String::from_utf8(bytes) else {
                if closed {
                    self.file_created_or_changed(&path);
                    self.disk_text.remove(&path);
                    continue;
                }
                if let Some(disk) = self.disk_text.get_mut(&path) {
                    disk.unavailable();
                }
                continue;
            };
            if text.contains('\0') {
                if closed {
                    self.file_created_or_changed(&path);
                    self.disk_text.remove(&path);
                    continue;
                }
                if let Some(disk) = self.disk_text.get_mut(&path) {
                    disk.unavailable();
                }
                continue;
            }
            if stamp != crate::disk::stamp(abs_path.as_ref()) {
                continue;
            }
            let Some(document::Content::String(shared)) = self.current_file_content(&path) else {
                if closed {
                    self.file_created_or_changed(&path);
                    self.disk_text.remove(&path);
                } else if let Some(disk) = self.disk_text.get_mut(&path) {
                    disk.unavailable();
                }
                continue;
            };
            let shared = shared.clone();
            let Some(disk) = self.disk_text.get_mut(&path) else {
                continue;
            };
            disk.observed();
            let delta = disk.changed(text, &shared);
            if let Some(delta) = delta {
                if let Err(err) = self.crdt_doc.apply_delta_to_doc(&delta, &path) {
                    if let Some(disk) = self.disk_text.get_mut(&path) {
                        disk.unavailable();
                    }
                    warn!("Unable to apply outside edit for {path}: {err}");
                    continue;
                }
                let _ = self.doc_changed_ping_tx.send(());
                self.broadcast_to_editors(
                    None,
                    &ComponentMessage::Edit {
                        file_path: path.clone(),
                        delta,
                    },
                )
                .await;
            }
            self.write_file(&path);
            if closed {
                self.disk_text.remove(&path);
            }
        }
    }

    fn file_removed(&mut self, relative_file_path: &RelativePath) {
        self.remove_file(relative_file_path);
        let _ = self.doc_changed_ping_tx.send(());
    }

    // We react to file creations and changes in the same way because macOS sometimes
    // registers a creation when the file is only changed. We check whether or not the CRDT
    // contains the file already in the `update_text` method anyway.
    fn file_created_or_changed(&mut self, relative_file_path: &RelativePath) {
        let file_path = self.absolute_path_for_file_path(relative_file_path);
        let new_content = match sandbox::read_file(&self.app_config.base_dir, &file_path) {
            Ok(content) => content,
            Err(e) => {
                warn!(
                    "The file watcher noticed a file creation/change for {relative_file_path}, \
                    but we couldn't read it: {e} (probably it was deleted after the change?)"
                );
                return;
            }
        };
        if let Ok(new_content) = String::from_utf8(new_content.clone()) {
            self.crdt_doc.update_text(&new_content, relative_file_path);
        } else {
            self.crdt_doc
                .set_file(document::Content::Bytes(new_content), relative_file_path);
        }
        let _ = self.doc_changed_ping_tx.send(());
    }

    #[must_use]
    fn apply_sync_message_to_doc(
        &mut self,
        message: AutomergeSyncMessage,
        peer_state: &mut SyncState,
    ) -> Vec<Patch> {
        let patches = self
            .crdt_doc
            .receive_sync_message_log_patches(message, peer_state);
        let _ = self.doc_changed_ping_tx.send(());
        patches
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

    async fn send_to_editor_client(&mut self, editor_id: &EditorId, message: OutgoingMessage) {
        let Some(connection) = self.editor_connections.get_mut(editor_id) else {
            return;
        };

        connection.1.send(message).await.unwrap_or_else(|err| {
            error!("Failed to send message to editor: {err} Removing editor.");
            self.editor_connections.remove(editor_id);
            self.release_files();
        });
    }

    fn write_files_changed_in_file_deltas(&mut self, file_deltas: &[FileTextDelta]) {
        // Collect file paths into a set, so we don't write files multiple times on complex
        // patches.
        let mut file_paths = HashSet::new();
        for FileTextDelta { file_path, .. } in file_deltas {
            file_paths.insert(file_path);
        }

        for file_path in file_paths {
            self.write_file(file_path);
        }
    }

    // 🧑 "make it work for three or more people reliably"
    /// Writes the file to disk, unless an open editor saves it itself: a second writer made VS
    /// Code's saves fail with "File Modified Since" in a live trial. Other open files are written,
    /// so that tools reading the disk, such as agents, see the shared text.
    fn write_file(&mut self, file_path: &RelativePath) {
        if self.editor_saves(file_path)
            || self
                .disk_text
                .get(file_path)
                .is_some_and(|disk| disk.is_saving() || disk.blocked)
        {
            return;
        }
        if let Some(document::Content::String(text)) = self.current_file_content(file_path) {
            let bytes = text.clone().into_bytes();
            self.ensure_file_has_bytes(file_path, &bytes);
        } else {
            warn!(
                "Failed to get content of file '{file_path}' when writing to disk. Key should have existed?"
            );
        }
    }

    fn ensure_file_has_bytes(&mut self, file_path: &RelativePath, bytes: &[u8]) {
        if git_forward::excluded(file_path) {
            return;
        }
        let abs_path = self.absolute_path_for_file_path(file_path);
        if let Some(disk) = self.disk_text.get_mut(file_path) {
            if disk.blocked || disk.is_saving() {
                return;
            }
            if disk.stamp.is_none() || crate::disk::stamp(abs_path.as_ref()) != disk.stamp {
                disk.blocked = true;
                return;
            }
            if bytes == disk.content.as_bytes() {
                return;
            }
        }
        if sandbox::exists(&self.app_config.base_dir, &abs_path)
            .expect("Failed to check for file existence before writing to it")
        {
            if !self.disk_text.contains_key(file_path) {
                if let Ok(current_bytes) = sandbox::read_file(&self.app_config.base_dir, &abs_path)
                {
                    if bytes == current_bytes {
                        debug!("File content is already the desired one, not writing.");
                        return;
                    }
                } else {
                    debug!("Failed to read {abs_path} to check for equal content before writing.");
                }
            }
        } else {
            info!("Creating file {file_path}.");
        }

        if self.persist {
            self.persist();
        }
        sandbox::write_file(&self.app_config.base_dir, &abs_path, bytes)
            .unwrap_or_else(|err| panic!("Failed to write to file {abs_path}: {err}"));
        let stamp = crate::disk::stamp(abs_path.as_ref());
        if let Some(disk) = self.disk_text.get_mut(file_path)
            && let Ok(text) = std::str::from_utf8(bytes)
        {
            text.clone_into(&mut disk.content);
            disk.stamp = stamp;
            disk.blocked = stamp.is_none();
        }
    }

    fn read_current_content_from_dir(&mut self, init: bool) {
        debug!("Reading current contents from disk (init: {init}).");
        let mut paths = sandbox::enumerate_non_ignored_files(&self.app_config);
        paths.extend(
            self.crdt_doc
                .files()
                .iter()
                .filter(|path| !git_forward::excluded(path))
                .map(|path| self.absolute_path_for_file_path(path).to_path_buf()),
        );
        paths.sort();
        paths.dedup();
        for file_path in paths {
            match sandbox::read_file(&self.app_config.base_dir, &file_path) {
                Ok(bytes) => {
                    let relative_file_path =
                        RelativePath::try_from_path(&self.app_config.base_dir, &file_path)
                            .expect("Walked file path should be within base directory");
                    if git_forward::excluded(&relative_file_path) {
                        continue;
                    }
                    if self.owns(&relative_file_path) {
                        if let Ok(text) = String::from_utf8(bytes.clone()) {
                            if init {
                                self.crdt_doc.set_file(
                                    document::Content::String(text.clone()),
                                    &relative_file_path,
                                );
                            } else {
                                self.crdt_doc.update_text(&text, &relative_file_path);
                            }
                        } else {
                            self.crdt_doc
                                .set_file(document::Content::Bytes(bytes), &relative_file_path);
                        }
                    }
                }
                Err(e) => {
                    warn!("Failed to read file '{}': {e}", file_path.display());
                }
            }
        }

        for relative_file_path in self.crdt_doc.files() {
            let absolute_file_path = self.absolute_path_for_file_path(&relative_file_path);
            if !sandbox::exists(&self.app_config.base_dir, &absolute_file_path)
                .expect(
                    "Should have been able to check for file existence while reading current directory content"
                )
                && self.owns(&relative_file_path)
                && !git_forward::excluded(&relative_file_path)
            {
                warn!(
                        "File {relative_file_path} exists in the CRDT, but not on disk. Deleting from CRDT."
                    );
                self.remove_file(&relative_file_path);
            }
        }
        let _ = self.doc_changed_ping_tx.send(());
    }

    /// Git reads disk, including files normally saved by an editor.
    fn flush_git_files(&self) -> Result<()> {
        for path in &self.files_open_in_editors {
            if git_forward::excluded(path) {
                continue;
            }
            let bytes = match self.current_file_content(path) {
                Some(document::Content::String(text)) => text.as_bytes(),
                Some(document::Content::Bytes(bytes)) => bytes,
                None => continue,
            };
            let absolute = self.absolute_path_for_file_path(path);
            if !sandbox::read_file(&self.app_config.base_dir, &absolute)
                .is_ok_and(|disk| disk == bytes)
            {
                sandbox::write_file(&self.app_config.base_dir, &absolute, bytes)?;
            }
        }
        Ok(())
    }

    fn current_file_content(&self, file_path: &RelativePath) -> Option<&document::Content> {
        self.crdt_doc.current_file_content(file_path)
    }

    fn file_content_at(&self, file_path: &RelativePath, heads: &[ChangeHash]) -> Result<String> {
        self.crdt_doc.file_content_at(file_path, heads)
    }

    fn remove_file(&mut self, file_path: &RelativePath) {
        if self.owns(file_path) {
            self.crdt_doc.remove_file(file_path);
        } else {
            // TODO: Once we remove the concept of ownership entirely, make sure to send proper
            // ComponentMessage to the editors that remove their entire content.
        }
    }

    /// Called when a component message is sent "into the core".
    /// Returns the component messages to send back to the editor that sent the component message.
    /// `from_editor` must be `None` if the component message originates from the "CRDT component".
    async fn process_component_message(
        &mut self,
        from_editor: Option<EditorId>,
        message: &ComponentMessage,
    ) -> Vec<ComponentMessage> {
        let mut to_editor = vec![];

        match message {
            ComponentMessage::SaveAborted { file_path } => {
                if let Some(disk) = self.disk_text.get_mut(file_path)
                    && let Some(editor) = from_editor
                {
                    disk.aborted(editor);
                }
                return to_editor;
            }
            ComponentMessage::Saved { file_path, content } => {
                if !self.disk_text.contains_key(file_path) {
                    return to_editor;
                }
                let abs_path = self.absolute_path_for_file_path(file_path);
                let stamp = crate::disk::stamp(abs_path.as_ref());
                let matches = stamp.is_some_and(|(_, len)| len == content.len() as u64)
                    && ((!self.disk_text[file_path].blocked
                        && self.disk_text[file_path].stamp == stamp)
                        || (sandbox::read_file(&self.app_config.base_dir, &abs_path)
                            .is_ok_and(|bytes| bytes == content.as_bytes())
                            && stamp == crate::disk::stamp(abs_path.as_ref())));
                if let Some(disk) = self.disk_text.get_mut(file_path) {
                    if let Some(editor) = from_editor {
                        disk.saved(editor, content);
                    }
                    if matches {
                        disk.stamp = stamp;
                        disk.observed();
                    }
                }
                return to_editor;
            }
            ComponentMessage::Saving { file_path } => {
                if let Some(disk) = self.disk_text.get_mut(file_path)
                    && let Some(editor) = from_editor
                {
                    disk.saving(editor);
                }
                return to_editor;
            }
            ComponentMessage::Open { file_path, content } => {
                if !self.disk_text.contains_key(file_path)
                    && from_editor.is_some_and(|id| {
                        self.editor_connections
                            .get(&id)
                            .is_some_and(|connection| connection.0.reconciles_disk(file_path))
                    })
                {
                    let abs_path = self.absolute_path_for_file_path(file_path);
                    let initial = sandbox::read_file(&self.app_config.base_dir, &abs_path)
                        .ok()
                        .and_then(|bytes| String::from_utf8(bytes).ok());
                    let mut disk = crate::disk::DiskText::new(initial.clone().unwrap_or_default());
                    disk.stamp = crate::disk::stamp(abs_path.as_ref());
                    disk.blocked = initial.is_none();
                    self.disk_text.insert(file_path.clone(), disk);
                }
                if self.files_open_in_editors.insert(file_path.clone()) {
                    self.save_files_open_in_editors();
                }
                if let Some(document::Content::String(crdt_content)) =
                    self.current_file_content(file_path)
                {
                    // We want to compare the content sent along with the "open" with the content
                    // that's known to the CRDT.
                    let chunks = dissimilar::diff(content, crdt_content);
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
                    self.crdt_doc
                        .set_file(document::Content::String(content.clone()), file_path);
                    let _ = self.doc_changed_ping_tx.send(());
                    self.write_file(file_path);
                }
            }
            ComponentMessage::Close { .. } => self.release_files(),
            ComponentMessage::Edit { file_path, delta } => {
                if delta
                    .0
                    .iter()
                    .all(|op| matches!(op, crate::types::TextOp::Retain(_)))
                {
                    return to_editor;
                }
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

                let _ = self.ephemeral_message_tx.send(new_cursor_state);
            }
        }

        self.broadcast_to_editors(from_editor, message).await;

        to_editor
    }

    // Send component message to all editors, excluding `exclude_id`.
    async fn broadcast_to_editors(
        &mut self,
        exclude_id: Option<EditorId>,
        message: &ComponentMessage,
    ) {
        let editor_ids: Vec<EditorId> = self.editor_connections.keys().copied().collect();
        for editor_id in editor_ids {
            if Some(editor_id) == exclude_id {
                continue;
            }

            self.send_to_editor(editor_id, message).await;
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
        // A failed send while handling this editor's message may have removed it.
        let Some((connection, _)) = self.editor_connections.get_mut(&editor_id) else {
            return all_responses;
        };

        for message in messages {
            let mut responses = connection.message_from_inside(&message);
            all_responses.append(&mut responses);
        }

        all_responses
    }

    async fn send_to_editor(&mut self, editor_id: EditorId, message: &ComponentMessage) {
        let messages_to_editor = self.process_in_editor(editor_id, vec![message.clone()]);

        for message_to_editor in messages_to_editor {
            self.send_to_editor_client(
                &editor_id,
                OutgoingMessage::Notification(message_to_editor),
            )
            .await;
        }
    }

    async fn react_to_ephemeral_message(&mut self, new_ephemeral_message: EphemeralMessage) {
        let cursor_id = new_ephemeral_message.cursor_id.clone();
        let cursor_state = new_ephemeral_message.cursor_state.clone();

        if let Some(existing_state) = self.ephemeral_states.get_mut(&cursor_id)
            && new_ephemeral_message.sequence_number <= existing_state.sequence_number
        {
            // We've already seen a newer ephemeral message for this cursor_id, thus ignoring
            // this older one.
            return;
        }
        self.ephemeral_states
            .insert(cursor_id.clone(), new_ephemeral_message.clone());

        // Broadcast to peers.
        let _ = self.ephemeral_message_tx.send(new_ephemeral_message);

        // Broadcast to editors.
        self.broadcast_to_editors(
            None,
            &ComponentMessage::Cursor {
                cursor_id,
                cursor_state,
            },
        )
        .await;
    }

    async fn maybe_delete_cursor_position(&mut self, cursor_id: &CursorId) {
        let message = ComponentMessage::Cursor {
            cursor_id: cursor_id.clone(),
            cursor_state: CursorState {
                name: None,
                // NOTE: The "cursor" message doesn't have a specific
                // deletion mechanism. We get around this by setting it to an empty file path,
                // which means it will disappear from any previous file path.
                file_path: RelativePath::new(""),
                ranges: vec![],
            },
        };

        self.process_component_message(None, &message).await;

        self.ephemeral_states.remove(cursor_id);
    }

    async fn run(&mut self) {
        let mut poll = tokio::time::interval(Duration::from_millis(100));
        loop {
            tokio::select! {
                message = self.doc_message_rx.recv() => {
                    let Some(message) = message else { break };
                    self.handle_message(message).await;
                }
                _ = poll.tick(), if !self.disk_text.is_empty() || !self.deferred_disk_messages.is_empty() => {
                    self.read_open_files().await;
                    let deferred = std::mem::take(&mut self.deferred_disk_messages);
                    for (path, message) in deferred {
                        if self.disk_text.get(&path).is_some_and(crate::disk::DiskText::settling) {
                            self.deferred_disk_messages.push((path, message));
                        } else {
                            self.handle_message(message).await;
                        }
                    }
                }
            }
        }
        debug!("Channel towards document handle has been closed (probably shutting down).");
    }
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
    ephemeral_message_tx: EphemeralMessageSender,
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

        // The document actor will send ephemeral messages for other peers to this channel.
        let (ephemeral_message_tx, _ephemeral_message_rx) =
            broadcast::channel::<EphemeralMessage>(100);

        let mut actor = DocumentActor::new(
            doc_message_rx,
            doc_changed_ping_tx.clone(),
            ephemeral_message_tx.clone(),
            app_config.clone(),
            init,
            is_host,
            persist,
        );

        let git = git_forward::GitHandle::new();
        tokio::spawn(async move { actor.run().await });

        Self {
            doc_message_tx,
            doc_changed_ping_tx,
            ephemeral_message_tx,
            git,
            is_host,
            base_dir: app_config.base_dir.clone(),
            next_id: Arc::default(),
        }
    }

    /// The TCP and socket connections will send messages through this when they receive something.
    pub async fn send_message(&self, message: DocMessage) {
        self.doc_message_tx
            .send(message)
            .await
            .expect("DocumentActor task has been killed");
    }

    #[must_use]
    pub fn subscribe_document_changes(&self) -> DocChangedReceiver {
        self.doc_changed_ping_tx.subscribe()
    }

    #[must_use]
    pub fn subscribe_ephemeral_messages(&self) -> EphemeralMessageReceiver {
        self.ephemeral_message_tx.subscribe()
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

    pub async fn git_finished(&self) {
        let (response_tx, response_rx) = oneshot::channel();
        self.send_message(DocMessage::GitFinished { response_tx })
            .await;
        let _ = response_rx.await;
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
    pub fn next_editor_id(&self) -> EditorId {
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

impl Daemon {
    // Launch the daemon. Optionally, connect to given peer.
    pub async fn new(app_config: AppConfig, init: bool, persist: bool) -> Result<Self> {
        let is_host = app_config.is_host();

        let document_handle = DocumentActorHandle::new(&app_config, init, is_host, persist);

        let base_dir = &app_config.base_dir;

        // Start socket listener.
        let socket_path = base_dir
            .join(config::CONFIG_DIR)
            .join(config::DEFAULT_SOCKET_NAME);
        editor::spawn_socket_listener(&socket_path, document_handle.clone())?;

        git_forward::start(document_handle.clone())?;

        // Start file watcher.
        spawn_file_watcher(&app_config, document_handle.clone());

        if persist {
            // Start persister.
            spawn_persister(document_handle.clone());
        }

        // Start connection manager.
        let connection_manager =
            peer::ConnectionManager::new(&app_config, document_handle.clone(), base_dir)
                .await
                .expect("Failed to start connection manager");
        let address = connection_manager.secret_address();

        if app_config.emit_secret_address {
            info!(
                "{}",
                &docstr!(format!
                    /// Others can connect by putting the following secret address in their .teamtype/config:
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
            while let Err(err) = connection_manager.connect(secret_address.clone()).await {
                n_attempts_left -= 1;
                if n_attempts_left == 0 {
                    return Err(err.context("Failed to connect to specified peer"));
                }
                if format!("{err:#}").contains("known protocol") {
                    return Err(err.context(
                        "The sharer runs a teamtype version that cannot sync with yours; install the same build on both sides",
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

        sandbox::remove_file(Path::new(&self.app_config.base_dir), &self.socket_path)
            .expect("Could not remove socket");
    }
}

// Spawn a file watcher and feed its events to the document_handle.
// In addition, a short timeout after the last event, do a full re-scan, so that we don't miss any
// file changes - the watcher isn't necessarily exhaustive.
fn spawn_file_watcher(app_config: &AppConfig, document_handle: DocumentActorHandle) {
    let mut event_rx = Watcher::spawn(app_config.clone());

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
}

fn spawn_persister(document_handle: DocumentActorHandle) {
    tokio::spawn(async move {
        let mut doc_changed_ping_rx = document_handle.subscribe_document_changes();

        document_handle.send_message(DocMessage::Persist).await;

        loop {
            match doc_changed_ping_rx.recv().await {
                Ok(()) => {
                    // The document has changed.
                }
                Err(RecvError::Closed) => {
                    panic!("Doc changed channel has been closed");
                }
                Err(RecvError::Lagged(_)) => {
                    // This is fine, the messages in this channel are just pings.
                    // It's fine if we miss some.
                    debug!("Doc changed ping channel lagged (this is probably fine).");
                }
            }

            document_handle.send_message(DocMessage::Persist).await;

            // Alternatively to sleeping, we could use a "back channel" in the Persist
            // message, so that the daemon tells us when it's done persisting.
            sleep(Duration::from_secs(1)).await;
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    //use crate::types::factories::*;

    mod document_actor {
        use futures::StreamExt;
        use tempfile::{TempDir, tempdir};

        use super::*;
        //use tracing_test::traced_test;

        impl DocumentActor {
            // TODO: Refactor, to reuse stuff from DocumentActorHandle constructor.
            fn setup_for_testing(directory: &TempDir) -> Self {
                // The document task will receive messages on this channel.
                let (_doc_message_tx, doc_message_rx) = mpsc::channel(1);

                // The document task will send a ping on this channel whenever it changes.
                // The sync tasks will subscribe to it, and react to it by syncing with the peers.
                let (doc_changed_ping_tx, _doc_changed_ping_rx) = broadcast::channel::<()>(1);

                // The document actor will send ephemeral messages for other peers to this channel.
                let (ephemeral_message_tx, _ephemeral_message_rx) =
                    broadcast::channel::<EphemeralMessage>(100);

                Self::new(
                    doc_message_rx,
                    doc_changed_ping_tx,
                    ephemeral_message_tx,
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

            async fn open_test_editor(
                &mut self,
                id: EditorId,
                path: &RelativePath,
            ) -> tokio::net::UnixStream {
                let (stream, peer) = tokio::net::UnixStream::pair().expect("Editor socket");
                let (_, writer) = tokio::io::split(stream);
                self.handle_message(DocMessage::NewEditorConnection(
                    id,
                    tokio_util::codec::FramedWrite::new(writer, editor::OutgoingProtocolCodec),
                ))
                .await;
                let document::Content::String(content) =
                    self.current_file_content(path).expect("File exists")
                else {
                    panic!("Expected text file");
                };
                self.react_to_message_from_editor(
                    id,
                    &EditorProtocolMessageFromEditor::Open {
                        uri: self
                            .absolute_path_for_file_path(path)
                            .to_file_uri()
                            .to_string(),
                        content: content.clone(),
                        saves_file: false,
                        disk_sync: true,
                    },
                )
                .await
                .expect("Open editor");
                peer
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

        #[test]
        fn read_contents_from_dir() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);

            actor.read_current_content_from_dir(true);

            actor.assert_file_content(&RelativePath::new("file1"), "content1");
            actor.assert_file_content(&RelativePath::new("file2"), "content2");
            actor.assert_file_content(&RelativePath::new("sub/file3"), "content3");
        }

        #[tokio::test]
        async fn idle_outside_write_wakes_the_actor_and_peer_sync() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let file = dir.path().join("file1");
            let peer = actor.open_test_editor(1, &path).await;
            let mut reader =
                tokio_util::codec::FramedRead::new(peer, tokio_util::codec::LinesCodec::new());
            let (_tx, rx) = mpsc::channel(1);
            actor.doc_message_rx = rx;
            let mut changes = actor.doc_changed_ping_tx.subscribe();
            std::fs::write(&file, "idle pull").expect("Outside write");
            tokio::time::timeout(Duration::from_secs(1), async {
                tokio::select! {
                    () = actor.run() => panic!("Actor stopped"),
                    result = reader.next() => {
                        let message = result.expect("Editor connected").expect("Editor message");
                        assert!(message.contains("\"method\":\"edit\""), "{message}");
                    }
                }
            })
            .await
            .expect("Idle pull arrives within one second");
            changes.try_recv().expect("Peer sync notified");
            actor.assert_file_content(&path, "idle pull");
        }

        #[tokio::test]
        async fn settling_file_does_not_delay_another_files_save() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            actor.files_open_in_editors.insert(path.clone());
            actor
                .disk_text
                .insert(path, crate::disk::DiskText::new("content1".into()));
            let saving_path = RelativePath::new("file2");
            let _peer = actor.open_test_editor(42, &saving_path).await;
            let incoming = IncomingMessage::Request {
                id: 1.into(),
                payload: EditorProtocolMessageFromEditor::Saving {
                    uri: actor
                        .absolute_path_for_file_path(&RelativePath::new("file2"))
                        .to_file_uri()
                        .to_string(),
                },
            };
            tokio::time::timeout(
                Duration::from_millis(100),
                actor.handle_message(DocMessage::FromEditor(42, incoming)),
            )
            .await
            .expect("Other files must remain responsive");
            assert!(actor.disk_text[&saving_path].is_saving());
        }

        #[tokio::test]
        async fn abandoned_save_does_not_hide_outside_write_or_allow_next_save() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let peer = actor.open_test_editor(1, &path).await;
            let mut reader =
                tokio_util::codec::FramedRead::new(peer, tokio_util::codec::LinesCodec::new());
            actor.disk_text.get_mut(&path).expect("Tracked").saving(1);
            let mut changes = actor.doc_changed_ping_tx.subscribe();
            std::fs::write(dir.path().join("file1"), "outside after failed save")
                .expect("Outside write");
            actor
                .handle_message(DocMessage::FromEditor(
                    1,
                    IncomingMessage::Request {
                        id: 1.into(),
                        payload: EditorProtocolMessageFromEditor::Saving {
                            uri: actor
                                .absolute_path_for_file_path(&path)
                                .to_file_uri()
                                .to_string(),
                        },
                    },
                ))
                .await;
            assert_eq!(actor.deferred_disk_messages.len(), 1);
            sleep(Duration::from_millis(350)).await;
            actor.read_open_files().await;
            actor.assert_file_content(&path, "outside after failed save");
            changes.try_recv().expect("Peer sync notified");
            let message = reader
                .next()
                .await
                .expect("Editor connected")
                .expect("Edit received");
            assert!(message.contains("\"method\":\"edit\""), "{message}");
            assert!(!actor.disk_text[&path].is_saving());
        }

        #[tokio::test]
        async fn saved_metadata_avoids_reads_for_unchanged_or_different_length_files() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let _peer = actor.open_test_editor(1, &path).await;
            let before = sandbox::READ_COUNT.with(std::cell::Cell::get);
            for content in ["content1", "different length"] {
                actor
                    .process_component_message(
                        Some(1),
                        &ComponentMessage::Saved {
                            file_path: path.clone(),
                            content: content.into(),
                        },
                    )
                    .await;
            }
            assert_eq!(sandbox::READ_COUNT.with(std::cell::Cell::get), before);
        }

        #[tokio::test]
        async fn saving_a_settling_file_is_queued_until_its_outside_edit_arrives() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let peer = actor.open_test_editor(1, &path).await;
            let mut reader =
                tokio_util::codec::FramedRead::new(peer, tokio_util::codec::LinesCodec::new());
            std::fs::write(dir.path().join("file1"), "outside").expect("Outside write");
            let message = DocMessage::FromEditor(
                1,
                IncomingMessage::Request {
                    id: 1.into(),
                    payload: EditorProtocolMessageFromEditor::Saving {
                        uri: actor
                            .absolute_path_for_file_path(&path)
                            .to_file_uri()
                            .to_string(),
                    },
                },
            );
            tokio::time::timeout(Duration::from_millis(100), actor.handle_message(message))
                .await
                .expect("Actor must not wait for disk");
            assert_eq!(actor.deferred_disk_messages.len(), 1);
            assert!(!actor.disk_text[&path].is_saving());
            let (_tx, rx) = mpsc::channel(1);
            actor.doc_message_rx = rx;
            tokio::time::timeout(Duration::from_secs(1), async {
                tokio::select! {
                    () = actor.run() => panic!("Actor stopped"),
                    () = async {
                        while let Some(message) = reader.next().await {
                            if message.expect("Editor message").contains("\"id\":1") { return; }
                        }
                        panic!("Editor disconnected");
                    } => {}
                }
            })
            .await
            .expect("Save acknowledged after file settles");
            actor.assert_file_content(&path, "outside");
            assert!(actor.disk_text[&path].is_saving());
        }

        #[tokio::test]
        async fn native_reload_precedes_typing_while_disk_is_settling() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let peer = actor.open_test_editor(1, &path).await;
            let mut reader =
                tokio_util::codec::FramedRead::new(peer, tokio_util::codec::LinesCodec::new());
            let uri = actor
                .absolute_path_for_file_path(&path)
                .to_file_uri()
                .to_string();
            std::fs::write(dir.path().join("file1"), "outside").expect("Outside write");
            let delta = serde_json::from_value(serde_json::json!([{
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 8}},
                "replacement": "outside"
            }]))
            .expect("Native reload delta");
            actor
                .handle_message(DocMessage::FromEditor(
                    1,
                    IncomingMessage::Request {
                        id: 1.into(),
                        payload: EditorProtocolMessageFromEditor::Reload {
                            uri: uri.clone(),
                            revision: 0,
                            delta,
                        },
                    },
                ))
                .await;
            let response = tokio::time::timeout(Duration::from_millis(100), reader.next())
                .await
                .expect("Reload must be accepted before later typing")
                .expect("Editor connected")
                .expect("Editor response");
            assert!(response.contains("\"id\":1"), "{response}");
            let delta = serde_json::from_value(serde_json::json!([{
                "range": {"start": {"line": 0, "character": 7}, "end": {"line": 0, "character": 7}},
                "replacement": " typed"
            }]))
            .expect("Typing before correction arrived");
            actor
                .handle_message(DocMessage::FromEditor(
                    1,
                    IncomingMessage::Notification {
                        payload: EditorProtocolMessageFromEditor::Edit {
                            uri,
                            revision: 0,
                            delta,
                        },
                    },
                ))
                .await;
            sleep(Duration::from_millis(350)).await;
            actor.read_open_files().await;
            actor.assert_file_content(&path, "outside typed");
        }

        #[tokio::test]
        async fn save_completion_releases_preparation_that_timed_out_while_settling() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let _peer = actor.open_test_editor(1, &path).await;
            let uri = actor
                .absolute_path_for_file_path(&path)
                .to_file_uri()
                .to_string();
            std::fs::write(dir.path().join("file1"), "outside").expect("Outside write");
            actor
                .handle_message(DocMessage::FromEditor(
                    1,
                    IncomingMessage::Request {
                        id: 1.into(),
                        payload: EditorProtocolMessageFromEditor::Saving { uri: uri.clone() },
                    },
                ))
                .await;
            assert_eq!(actor.deferred_disk_messages.len(), 1);
            std::fs::write(dir.path().join("file1"), "editor save")
                .expect("Native save after timeout");
            actor
                .handle_message(DocMessage::FromEditor(
                    1,
                    IncomingMessage::Notification {
                        payload: EditorProtocolMessageFromEditor::Saved {
                            uri,
                            content: "editor save".into(),
                        },
                    },
                ))
                .await;
            assert!(actor.deferred_disk_messages.is_empty());
            assert!(!actor.disk_text[&path].is_saving());
        }

        #[tokio::test]
        async fn skipped_write_is_retried_after_unchanged_disk_settles_and_closes() {
            for close in [false, true] {
                let dir = setup_filesystem_for_testing();
                let mut actor = DocumentActor::setup_for_testing(&dir);
                let path = RelativePath::new("file1");
                let file = dir.path().join("file1");
                actor.files_open_in_editors.insert(path.clone());
                actor
                    .disk_text
                    .insert(path.clone(), crate::disk::DiskText::new("content1".into()));
                actor.read_open_files().await;
                actor
                    .crdt_doc
                    .set_file(document::Content::String("peer typing".into()), &path);
                actor.write_file(&path);
                if close {
                    actor.release_files();
                }
                sleep(Duration::from_millis(350)).await;
                actor.read_open_files().await;
                assert_eq!(std::fs::read_to_string(file).expect("Disk"), "peer typing");
                assert_eq!(actor.disk_text.contains_key(&path), !close);
            }
        }

        #[tokio::test]
        async fn closing_initially_binary_file_releases_disk_state() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let file = dir.path().join("file1");
            std::fs::write(&file, [0xff]).expect("Binary file");
            let mut disk = crate::disk::DiskText::new(String::new());
            disk.stamp = crate::disk::stamp(&file);
            disk.unavailable();
            actor.disk_text.insert(path.clone(), disk);
            actor.files_open_in_editors.insert(path.clone());
            actor.release_files();
            actor.read_open_files().await;
            assert!(!actor.disk_text.contains_key(&path));
            assert_eq!(std::fs::read(file).expect("Binary bytes"), [0xff]);
        }

        #[test]
        fn daemon_writes_do_not_read_the_file_back() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let mut disk = crate::disk::DiskText::new("content1".into());
            disk.stamp = crate::disk::stamp(&dir.path().join("file1"));
            actor.disk_text.insert(path.clone(), disk);
            let before = sandbox::READ_COUNT.with(std::cell::Cell::get);
            actor.ensure_file_has_bytes(&path, b"new content");
            assert_eq!(sandbox::READ_COUNT.with(std::cell::Cell::get), before);
            assert_eq!(
                std::fs::read(dir.path().join("file1")).expect("Written bytes"),
                b"new content"
            );
        }

        #[tokio::test]
        async fn reload_identity_does_not_notify_peers_or_other_editors() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let mut changes = actor.doc_changed_ping_tx.subscribe();
            let mut delta = TextDelta::default();
            delta.retain(8);
            actor
                .process_component_message(
                    Some(1),
                    &ComponentMessage::Edit {
                        file_path: RelativePath::new("file1"),
                        delta,
                    },
                )
                .await;
            assert!(changes.try_recv().is_err());
        }

        #[tokio::test]
        async fn outside_write_before_queued_typing_reaches_the_editor() {
            for saves_file in [false, true] {
                let dir = setup_filesystem_for_testing();
                let mut actor = DocumentActor::setup_for_testing(&dir);
                let path = RelativePath::new("file1");
                let uri = actor
                    .absolute_path_for_file_path(&path)
                    .to_file_uri()
                    .to_string();
                let (stream, peer) = tokio::net::UnixStream::pair().expect("Editor socket");
                let (_, writer) = tokio::io::split(stream);
                actor
                    .handle_message(DocMessage::NewEditorConnection(
                        1,
                        tokio_util::codec::FramedWrite::new(writer, editor::OutgoingProtocolCodec),
                    ))
                    .await;
                actor
                    .react_to_message_from_editor(
                        1,
                        &EditorProtocolMessageFromEditor::Open {
                            uri: uri.clone(),
                            content: "content1".into(),
                            saves_file,
                            disk_sync: true,
                        },
                    )
                    .await
                    .expect("Open file");
                std::fs::write(dir.path().join("file1"), "pulled").expect("Outside write");
                let delta = serde_json::from_value(serde_json::json!([{
                    "range": {"start": {"line": 0, "character": 8},
                              "end": {"line": 0, "character": 8}},
                    "replacement": " typed"
                }]))
                .expect("Editor delta");
                actor
                    .handle_message(DocMessage::FromEditor(
                        1,
                        IncomingMessage::Notification {
                            payload: EditorProtocolMessageFromEditor::Edit {
                                uri,
                                revision: 0,
                                delta,
                            },
                        },
                    ))
                    .await;
                actor.read_open_files().await;
                sleep(Duration::from_millis(350)).await;
                actor.read_open_files().await;
                actor.assert_file_content(&path, "pulled typed");
                let mut reader =
                    tokio_util::codec::FramedRead::new(peer, tokio_util::codec::LinesCodec::new());
                let message = tokio::time::timeout(Duration::from_secs(1), reader.next())
                    .await
                    .expect("Outside edit sent to editor")
                    .expect("Editor connection open")
                    .expect("Editor message");
                assert!(message.contains("\"method\":\"edit\""), "{message}");
            }
        }

        #[tokio::test]
        async fn unchanged_large_open_file_needs_no_content_reads_per_message() {
            let dir = setup_filesystem_for_testing();
            let content = "large file\n".repeat(100_000);
            let file = dir.path().join("file1");
            std::fs::write(&file, &content).expect("Large file");
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let mut disk = crate::disk::DiskText::new(content);
            disk.stamp = crate::disk::stamp(&file);
            actor.disk_text.insert(path.clone(), disk);
            actor.files_open_in_editors.insert(path.clone());
            let before = sandbox::READ_COUNT.with(std::cell::Cell::get);
            for _ in 0..5 {
                actor.read_open_files().await;
            }
            assert_eq!(sandbox::READ_COUNT.with(std::cell::Cell::get), before);
        }

        #[tokio::test]
        async fn legacy_autosave_before_queued_edit_does_not_duplicate_text() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let uri = actor
                .absolute_path_for_file_path(&path)
                .to_file_uri()
                .to_string();
            let (stream, _peer) = tokio::net::UnixStream::pair().expect("Editor socket");
            let (_, writer) = tokio::io::split(stream);
            actor
                .handle_message(DocMessage::NewEditorConnection(
                    1,
                    tokio_util::codec::FramedWrite::new(writer, editor::OutgoingProtocolCodec),
                ))
                .await;
            let open = IncomingMessage::from_jsonrpc(
                &serde_json::json!({
                    "jsonrpc": "2.0", "method": "open", "params": {
                        "uri": uri, "content": "content1", "savesFile": true
                    }
                })
                .to_string(),
            )
            .expect("Legacy open without capabilities");
            actor.handle_message(DocMessage::FromEditor(1, open)).await;
            for (n, text) in [(8, "content1a"), (9, "content1ab")] {
                std::fs::write(dir.path().join("file1"), text).expect("Legacy autosave");
                let delta = serde_json::from_value(serde_json::json!([{
                    "range": {"start": {"line": 0, "character": n},
                              "end": {"line": 0, "character": n}},
                    "replacement": if n == 8 { "a" } else { "b" }
                }]))
                .expect("Editor delta");
                actor
                    .handle_message(DocMessage::FromEditor(
                        1,
                        IncomingMessage::Notification {
                            payload: EditorProtocolMessageFromEditor::Edit {
                                uri: uri.clone(),
                                revision: 0,
                                delta,
                            },
                        },
                    ))
                    .await;
            }
            actor.assert_file_content(&path, "content1ab");
            assert_eq!(
                std::fs::read(dir.path().join("file1")).expect("Saved bytes"),
                b"content1ab"
            );
        }

        #[tokio::test]
        async fn partial_outside_write_is_not_shared_or_overwritten() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            actor.files_open_in_editors.insert(path.clone());
            actor
                .disk_text
                .insert(path.clone(), crate::disk::DiskText::new("content1".into()));
            std::fs::write(dir.path().join("file1"), "").expect("Truncate");
            actor.read_open_files().await;
            actor.assert_file_content(&path, "content1");
            actor.write_file(&path);
            assert_eq!(std::fs::read(dir.path().join("file1")).expect("Read"), b"");
            std::fs::write(dir.path().join("file1"), "complete").expect("Finish write");
            actor.read_open_files().await;
            sleep(Duration::from_millis(350)).await;
            actor.read_open_files().await;
            actor.assert_file_content(&path, "complete");
        }

        #[test]
        fn unobserved_write_is_not_overwritten_or_absorbed_as_baseline() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            actor
                .disk_text
                .insert(path.clone(), crate::disk::DiskText::new("content1".into()));
            std::fs::write(dir.path().join("file1"), "outside").expect("Outside write");
            actor.ensure_file_has_bytes(&path, b"content1 typed");
            assert_eq!(
                std::fs::read(dir.path().join("file1")).expect("Read"),
                b"outside"
            );
            assert_eq!(actor.disk_text[&path].content, "content1");
        }

        #[tokio::test]
        async fn deleted_renamed_and_binary_open_files_are_not_recreated() {
            for replacement in [None, Some(vec![0xff, 0xfe]), Some(vec![0])] {
                let dir = setup_filesystem_for_testing();
                let mut actor = DocumentActor::setup_for_testing(&dir);
                let path = RelativePath::new("file1");
                actor.files_open_in_editors.insert(path.clone());
                actor
                    .disk_text
                    .insert(path.clone(), crate::disk::DiskText::new("content1".into()));
                std::fs::rename(dir.path().join("file1"), dir.path().join("moved"))
                    .expect("Rename");
                if let Some(bytes) = &replacement {
                    std::fs::write(dir.path().join("file1"), bytes).expect("Binary replacement");
                }
                actor.read_open_files().await;
                sleep(Duration::from_millis(350)).await;
                actor.read_open_files().await;
                actor.ensure_file_has_bytes(&path, b"content1 typed");
                assert_eq!(std::fs::read(dir.path().join("file1")).ok(), replacement);
                assert_eq!(
                    std::fs::read(dir.path().join("moved")).expect("Renamed file"),
                    b"content1"
                );
            }
        }

        #[tokio::test]
        async fn closing_a_deleted_open_file_does_not_recreate_it() {
            let dir = setup_filesystem_for_testing();
            let mut actor = DocumentActor::setup_for_testing(&dir);
            let path = RelativePath::new("file1");
            let file = dir.path().join("file1");
            let mut disk = crate::disk::DiskText::new("content1".into());
            disk.stamp = crate::disk::stamp(&file);
            actor.disk_text.insert(path.clone(), disk);
            actor.files_open_in_editors.insert(path.clone());
            std::fs::remove_file(&file).expect("Delete outside");
            actor.release_files();
            assert!(!file.exists());
            actor.read_open_files().await;
            assert!(!file.exists());
            assert!(!actor.crdt_doc.file_exists(&path));
            assert!(!actor.disk_text.contains_key(&path));
        }
    }
}
