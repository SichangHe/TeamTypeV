// SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::{collections::HashMap, mem};

use anyhow::{Context, Result, bail};
use async_trait::async_trait;
use automerge::sync::{Message as AutomergeSyncMessage, State as AutomergeSyncState};
use tokio::sync::{broadcast::error::RecvError, oneshot};
use tracing::{debug, error, warn};

use crate::config::JOINED_MARKER;
use crate::daemon::{DocMessage, DocumentActorHandle, PeerId};
use crate::git_forward::Response;
use crate::outbox::PeerOutbox;
use crate::perf;
pub use crate::wire::{PeerMessage, repeats};

#[async_trait]
pub trait Connection<T>: Send + Sync {
    async fn send(&mut self, message: T) -> Result<()>;
    async fn next(&mut self) -> Result<T>;
}

/// Transport-agnostic logic of how to sync with another peer.
/// Exchanges [`PeerMessage`]s with the connection, and communicates with the document on the other side.
/// Maintains the sync state.
pub struct SyncActor {
    peer_id: PeerId,
    peer_state: AutomergeSyncState,
    /// The last sync message sent: repeating it on this reliable connection changes nothing.
    last_sync_message: Option<Vec<u8>>,
    document_handle: DocumentActorHandle,
    connection: Box<dyn Connection<PeerMessage>>,
    /// Whether we connected to the peer, as a joiner does to the sharer, and not it to us.
    dialed: bool,
    pending_git: HashMap<u64, tokio::sync::mpsc::Sender<Response>>,
    running_git: HashMap<u64, oneshot::Sender<()>>,
    git_output: tokio::sync::mpsc::Sender<(u64, Response)>,
    git_output_rx: tokio::sync::mpsc::Receiver<(u64, Response)>,
    git_credits: HashMap<u64, std::sync::Arc<tokio::sync::Semaphore>>,
    git_ack: tokio::sync::mpsc::Sender<u64>,
    git_ack_rx: tokio::sync::mpsc::Receiver<u64>,
    git_inputs: HashMap<u64, crate::git_forward::InputWriter>,
    git_input_tx: tokio::sync::mpsc::Sender<PeerMessage>,
    git_input_rx: tokio::sync::mpsc::Receiver<PeerMessage>,
    git_input_acks: HashMap<u64, tokio::sync::mpsc::Sender<()>>,
    git_uploads: HashMap<u64, tokio::task::AbortHandle>,
    git_tasks: tokio::task::JoinSet<()>,
}

/// The document's task has stopped, as while the daemon stops: the sync task ends quietly.
#[derive(Debug)]
pub struct DocumentGone;

impl std::fmt::Display for DocumentGone {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("The document's task has stopped")
    }
}

impl std::error::Error for DocumentGone {}

impl SyncActor {
    pub fn new(
        document_handle: DocumentActorHandle,
        connection: Box<dyn Connection<PeerMessage>>,
        dialed: bool,
    ) -> Self {
        let (git_output, git_output_rx) = tokio::sync::mpsc::channel(8);
        let (git_ack, git_ack_rx) = tokio::sync::mpsc::channel(8);
        let (git_input_tx, git_input_rx) = tokio::sync::mpsc::channel(1);
        Self {
            peer_id: document_handle.next_connection_id(),
            git_inputs: HashMap::new(),
            git_input_tx,
            git_input_rx,
            git_input_acks: HashMap::new(),
            git_uploads: HashMap::new(),
            git_tasks: tokio::task::JoinSet::new(),
            git_credits: HashMap::new(),
            git_ack,
            git_ack_rx,
            pending_git: HashMap::new(),
            running_git: HashMap::new(),
            git_output,
            git_output_rx,
            peer_state: AutomergeSyncState::new(),
            last_sync_message: None,
            document_handle,
            connection,
            dialed,
        }
    }

    async fn receive_peer_message(&mut self, message: PeerMessage) -> Result<()> {
        let (response_tx, response_rx) = oneshot::channel();
        match message {
            PeerMessage::Sync(message_buf) => {
                let timer = perf::timer("sync.receive");
                let bytes = message_buf.len() as u64;
                let message = AutomergeSyncMessage::decode(&message_buf)?;
                self.document_handle
                    .send_message(DocMessage::ReceiveSyncMessage {
                        message,
                        state: mem::take(&mut self.peer_state),
                        response_tx,
                    })
                    .await;
                self.peer_state = response_rx.await.map_err(|_| DocumentGone)?;
                // Includes the wait for the document actor; `doc.ReceiveSyncMessage` is its share.
                timer.done(&[("bytes", bytes)]);
            }
            PeerMessage::Ephemeral(cursor) => {
                self.document_handle
                    .send_message(DocMessage::ReceiveEphemeral(cursor))
                    .await;
            }
            PeerMessage::Hello(theirs) => self.check_history(&theirs).await?,
            PeerMessage::Heartbeat => {}
            PeerMessage::GitRequest(request) => {
                if !self.document_handle.is_host() {
                    bail!("Only the sharer accepts Git requests");
                }
                self.connection
                    .send(PeerMessage::GitResponse(request.id, Response::Accepted))
                    .await?;
                let id = request.id;
                let (input, writer) = crate::git_forward::Input::new()?;
                self.git_inputs.insert(id, writer);
                let (response, mut responses) = tokio::sync::mpsc::channel(8);
                let git = self.document_handle.git.clone();
                let output = self.git_output.clone();
                let (cancel, mut cancelled) = oneshot::channel();
                self.running_git.insert(id, cancel);
                let credit = std::sync::Arc::new(tokio::sync::Semaphore::new(1));
                self.git_credits.insert(id, credit.clone());
                self.git_tasks.spawn(async move {
                    let queued = tokio::select! {
                        result = git.enqueue(crate::git_forward::Job { request, response, input }) => result.is_ok(),
                        _ = &mut cancelled => return,
                    };
                    if !queued {
                        let _ = output
                            .send((id, Response::Error("Git worker stopped".into())))
                            .await;
                        return;
                    }
                    loop {
                        tokio::select! {
                            response = responses.recv() => {
                                let Some(response) = response else { break; };
                                let finished = response.finished();
                                let sent = tokio::select! {
                                    result = async {
                                        let Ok(Ok(permit)) = tokio::time::timeout(crate::git_forward::OUTPUT_TIMEOUT, credit.acquire()).await else { return false; };
                                        permit.forget();
                                        output.send((id, response)).await.is_ok()
                                    } => result,
                                    _ = &mut cancelled => false,
                                };
                                if !sent || finished { break; }
                            }
                            () = output.closed() => break,
                            _ = &mut cancelled => break,
                        }
                    }
                });
            }
            PeerMessage::GitInput(id, bytes) => {
                if let Some(input) = self.git_inputs.get_mut(&id) {
                    input.write(&bytes)?;
                    if bytes.is_empty() {
                        self.git_inputs.remove(&id);
                    } else {
                        self.connection.send(PeerMessage::GitInputAck(id)).await?;
                    }
                }
            }
            PeerMessage::GitResponse(id, response) => {
                if self.document_handle.is_host() {
                    bail!("Unexpected Git response on the sharer");
                }
                let finished = response.finished();
                let acknowledge = !matches!(response, Response::Accepted);
                if let Some(sender) = self.pending_git.get(&id).cloned() {
                    let ack = self.git_ack.clone();
                    self.git_tasks.spawn(async move {
                        if sender.send(response).await.is_ok() && acknowledge {
                            let _ = ack.send(id).await;
                        }
                    });
                } else {
                    self.connection.send(PeerMessage::GitCancel(id)).await?;
                }
                if finished {
                    self.pending_git.remove(&id);
                    self.git_input_acks.remove(&id);
                    if let Some(upload) = self.git_uploads.remove(&id) {
                        upload.abort();
                    }
                }
            }
            PeerMessage::GitInputAck(id) => {
                if let Some(ack) = self.git_input_acks.get(&id) {
                    let _ = ack.try_send(());
                }
            }
            PeerMessage::GitCancel(id) => {
                self.git_inputs.remove(&id);
                self.git_input_acks.remove(&id);
                self.git_credits.remove(&id);
                if let Some(cancel) = self.running_git.remove(&id) {
                    let _ = cancel.send(());
                }
            }
            PeerMessage::GitAck(id) => {
                if let Some(credit) = self.git_credits.get(&id) {
                    credit.add_permits(1);
                }
            }
        }
        Ok(())
    }

    /// At a joiner: refuses to merge a history other than the sharer's. Merging two histories
    /// replaces each file both have with one side's version wholesale, which once reverted the
    /// sharer's files to a joiner's stale copies. The sharer's history wins: the joiner drops its
    /// own and stops, and joining again takes the sharer's files.
    ///
    /// Only the peer we connected to can be the sharer. One that connected to us, such as a web
    /// guest, must not make us drop our history: its connection is refused.
    async fn check_history(&self, theirs: &str) -> Result<()> {
        if self.document_handle.is_host() {
            return Ok(());
        }
        if theirs.is_empty() {
            self.note_joined();
            return Ok(());
        }
        let (mine, has_files) = self.document_handle.history_id().await;
        if mine.as_deref() == Some(theirs) || (mine.is_none() && !has_files) {
            self.note_joined();
            return Ok(());
        }
        if !self.dialed {
            bail!("The peer holds another history than ours");
        }
        error!(
            "The sharer started a new history, so your changes here cannot be merged with theirs. Nothing was overwritten. Save any changes you made since you were last connected elsewhere, then run `teamtypev join` again; it asks before replacing this directory's files with the sharer's."
        );
        let base_dir = self.document_handle.base_dir();
        // So that the next join asks before overwriting. First, so that a kill in between cannot
        // leave a directory without a history that does not ask.
        let _ = std::fs::remove_file(base_dir.join(JOINED_MARKER));
        let _ = crate::store::discard(base_dir);
        std::process::exit(1);
    }

    /// Notes that the files here and the sharer's are one history, so that the next join does not
    /// ask. Only this task writes or removes the note: a second one that wrote it because the
    /// connection stood could do so after the history was refused.
    fn note_joined(&self) {
        if !self.dialed {
            return;
        }
        let base_dir = self.document_handle.base_dir();
        if let Err(error) = crate::sandbox::write_file(base_dir, &base_dir.join(JOINED_MARKER), b"")
        {
            warn!("Could not note that this directory joined; the next join asks again: {error:#}");
        }
    }

    /// Sends the text that the peer lacks, then the cursors that wait for it.
    async fn sync_peer(&mut self) -> Result<()> {
        let timer = perf::timer("sync.generate");
        let (response_tx, response_rx) = oneshot::channel();
        self.document_handle
            .send_message(DocMessage::GenerateSyncMessage {
                peer_id: self.peer_id,
                state: mem::take(&mut self.peer_state),
                response_tx,
            })
            .await;
        let (ps, message, cursors) = response_rx.await.map_err(|_| DocumentGone)?;
        self.peer_state = ps;
        if let Some(message) = message {
            let encoded = message.encode();
            // Two peers that both wait for a change only a third peer has answer each other's
            // identical requests forever (each message makes the other generate one), burning
            // CPU and bandwidth until the third peer connects. Sending the same message again
            // on an ordered, reliable connection cannot help.
            if repeats(&mut self.last_sync_message, &encoded) {
                perf::event("sync.repeat_skipped", &[]);
            } else {
                let bytes = encoded.len() as u64;
                timer.done(&[("bytes", bytes)]);
                let send_timer = perf::timer("sync.send");
                self.connection.send(PeerMessage::Sync(encoded)).await?;
                send_timer.done(&[("bytes", bytes)]);
            }
        }
        for cursor in cursors {
            self.connection.send(PeerMessage::Ephemeral(cursor)).await?;
        }
        Ok(())
    }

    // Convention: If this method returns an Ok, the connection timed out.
    // On other errors, it returns an Err.
    pub async fn run(mut self) -> Result<()> {
        let mut doc_changed_ping_rx = self.document_handle.subscribe_document_changes();
        let (outbox, _alive) = PeerOutbox::new();
        self.document_handle
            .send_message(DocMessage::NewPeer(self.peer_id, outbox))
            .await;
        let mut git_requests = self.document_handle.git.outgoing.subscribe();

        let (history, _) = self.document_handle.history_id().await;
        self.connection
            .send(PeerMessage::Hello(history.unwrap_or_default()))
            .await?;

        // Kick off initial synchronization with peer.
        self.sync_peer().await?;

        let mut git_cleanup = tokio::time::interval(std::time::Duration::from_millis(50));
        loop {
            tokio::select! {
                _ = self.git_tasks.join_next(), if !self.git_tasks.is_empty() => {}
                _ = git_cleanup.tick() => {
                    let closed: Vec<_> = self.pending_git.iter().filter(|(_, sender)| sender.is_closed()).map(|(&id, _)| id).collect();
                    for id in closed {
                        self.pending_git.remove(&id);
                        self.git_input_acks.remove(&id);
                        if let Some(upload) = self.git_uploads.remove(&id) {
                            upload.abort();
                        }
                        self.connection.send(PeerMessage::GitCancel(id)).await?;
                    }
                    self.running_git.retain(|_, cancel| !cancel.is_closed());
                    self.git_inputs.retain(|id, _| self.running_git.contains_key(id));
                    self.git_credits.retain(|id, _| self.running_git.contains_key(id));
                    self.git_input_acks.retain(|_, ack| !ack.is_closed());
                }
                // As doc_changed_ping_rx is a broadcast channel our understanding is,
                // that this breaks a potential cyclic deadlock between SyncerActor
                // and TCPActor (e.g. when TCPWriteActor.send blocks).
                doc_ping = doc_changed_ping_rx.recv() => {
                    match doc_ping {
                        Ok(()) => { self.sync_peer().await?; }
                        Err(RecvError::Closed) => {
                            panic!("Doc changed channel has been closed");
                        }
                        Err(RecvError::Lagged(_)) => {
                            // This is fine, the messages in this channel are just pings.
                            // It's fine if we miss some.
                            debug!("Doc changed ping channel lagged (this is probably fine).");
                        }
                    }
                }
                request = git_requests.recv(), if !self.document_handle.is_host() => {
                    let job = request.context("Git request channel lagged; reconnect")?;
                    self.pending_git.insert(job.request.id, job.response.clone());
                    self.sync_peer().await?;
                    let sender = self.git_input_tx.clone();
                    let (ack, mut acknowledgements) = tokio::sync::mpsc::channel(1);
                    self.git_input_acks.insert(job.request.id, ack);
                    let id = job.request.id;
                    let upload = self.git_tasks.spawn(async move {
                        let id = job.request.id;
                        let result: Result<()> = async {
                            sender.send(PeerMessage::GitRequest(job.request)).await?;
                            let mut input = job.input.reader().await?;
                            let mut bytes = vec![0; crate::git_forward::INPUT_CHUNK];
                            loop {
                                let count = input.read(&mut bytes).await?;
                                sender.send(PeerMessage::GitInput(id, bytes[..count].to_vec())).await?;
                                if count == 0 { return Ok(()); }
                                acknowledgements.recv().await.context("Git stdin upload cancelled")?;
                            }
                        }.await;
                        if let Err(error) = result {
                            let _ = job.response.send(Response::Error(format!("Could not forward Git stdin: {error:#}"))).await;
                            let _ = sender.send(PeerMessage::GitCancel(id)).await;
                        }
                    });
                    self.git_uploads.insert(id, upload);
                }
                Some(input) = self.git_input_rx.recv() => {
                    self.connection.send(input).await?;
                }
                Some((id, response)) = self.git_output_rx.recv() => {
                    self.connection.send(PeerMessage::GitResponse(id, response)).await?;
                }
                Some(id) = self.git_ack_rx.recv() => {
                    self.connection.send(PeerMessage::GitAck(id)).await?;
                }
                message = self.connection.next() => {
                    self.receive_peer_message(message?).await?;
                }
            }
        }
    }
}

#[cfg(test)]
#[expect(clippy::disallowed_methods, reason = "a test starts programs itself")]
mod tests {
    use super::*;
    use crate::config::AppConfig;
    use crate::document::{Content, Document};
    use crate::path::RelativePath;
    use crate::types::{CursorState, EphemeralMessage};
    use std::process::Command;

    fn from_hex(hex: &str) -> Vec<u8> {
        (0..hex.len())
            .step_by(2)
            .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).expect("hex digit"))
            .collect()
    }

    /// Two peers that both hold a change whose dependency only a third peer has (found by the
    /// randomized replay test hanging in CI): Automerge keeps generating the same request and
    /// answer for both, so they would exchange messages for ever.
    #[test]
    fn two_peers_missing_the_same_dependency_stop_repeating_themselves() {
        const A: &str = "856f4a838d974ad000de0102106f0caf78d94656e659dd3cf3331972b610786b682fd7094c2084883c7c987890b601debc3a32f25aa15fa5fec603d29cf4d5fddad54a3e79d91414c22d96fb7340650701030303130323024003430256020e010602081104130815162104230934024206560457058001068101028301027e01007e01007e020802007e00017f000207000203010500000203017f03040500070300000502007f0602017e0566696c657306737461746573030466696c6500050201080003017c02057a0203010505020003040501050005167873616d650200020106000200020501856f4a832eb3d2f3016b01d5e32ee254fa2362d457d7c88498a8bef22a978284163986afeff6ba6b2314e6107f689c143f63f2111c613c6672ec8f89020900000110786b682fd7094c2084883c7c987890b608010202021506340142025602570170027f017f017f0466696c65017f017f17787f00";
        const B: &str = "856f4a838d974ad000de0102106f0caf78d94656e659dd3cf3331972b610786b682fd7094c2084883c7c987890b601debc3a32f25aa15fa5fec603d29cf4d5fddad54a3e79d91414c22d96fb7340650701030303130323024003430256020e010602081104130815162104230934024206560457058001068101028301027e01007e01007e020802007e00017f000207000203010500000203017f03040500070300000502007f0602017e0566696c657306737461746573030466696c6500050201080003017c02057a0203010505020003040501050005167873616d650200020106000200020501856f4a832eb3d2f3016b01d5e32ee254fa2362d457d7c88498a8bef22a978284163986afeff6ba6b2314e6107f689c143f63f2111c613c6672ec8f89020900000110786b682fd7094c2084883c7c987890b608010202021506340142025602570170027f017f017f0466696c65017f017f17787f00";
        let (mut a, mut b) = (Document::load(&from_hex(A)), Document::load(&from_hex(B)));
        let (mut sa, mut sb) = (AutomergeSyncState::new(), AutomergeSyncState::new());
        let (mut last_a, mut last_b) = (None, None);
        let mut sent = 0;
        for _ in 0..200 {
            let (ma, mb) = (
                a.generate_sync_message(&mut sa),
                b.generate_sync_message(&mut sb),
            );
            let ma = ma.filter(|m| !repeats(&mut last_a, &m.clone().encode()));
            let mb = mb.filter(|m| !repeats(&mut last_b, &m.clone().encode()));
            if ma.is_none() && mb.is_none() {
                break;
            }
            sent += usize::from(ma.is_some()) + usize::from(mb.is_some());
            if let Some(m) = ma {
                let _ = b.receive_sync_message_log_patches(m, &mut sb);
            }
            if let Some(m) = mb {
                let _ = a.receive_sync_message_log_patches(m, &mut sa);
            }
        }
        assert!(sent < 12, "{sent} messages: the exchange did not settle");
    }

    struct UnusedConnection;

    #[async_trait]
    impl Connection<PeerMessage> for UnusedConnection {
        async fn send(&mut self, _: PeerMessage) -> Result<()> {
            unreachable!("History checks do not use the transport")
        }

        async fn next(&mut self) -> Result<PeerMessage> {
            unreachable!("History checks do not use the transport")
        }
    }

    /// While the daemon stops, a sync task that is mid-message used to panic (and the panic hook
    /// turned a clean Ctrl+C into exit code 1); it must end with a plain error.
    #[tokio::test]
    async fn sync_task_ends_quietly_when_the_document_task_is_gone() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let config = AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..AppConfig::default()
        };
        let mut state = AutomergeSyncState::new();
        let mut doc = Document::default();
        let message = doc
            .generate_sync_message(&mut state)
            .context("a fresh document has a sync message")?;
        let handle = DocumentActorHandle::stopped(&config);
        let mut syncer = SyncActor::new(handle, Box::new(UnusedConnection), true);
        let err = syncer
            .receive_peer_message(PeerMessage::Sync(message.encode()))
            .await
            .expect_err("nobody answers");
        assert!(err.is::<DocumentGone>(), "{err:#}");
        let err = syncer.sync_peer().await.expect_err("nobody answers");
        assert!(err.is::<DocumentGone>(), "{err:#}");
        Ok(())
    }

    fn fixture(base_dir: &std::path::Path, history: Option<&str>, has_files: bool) -> Result<()> {
        std::fs::create_dir(base_dir.join(".teamtypev"))?;
        let mut document = Document::default();
        if let Some(history) = history {
            let mut bytes = vec![0xff];
            bytes.extend_from_slice(history.as_bytes());
            document.set_file(
                Content::Bytes(bytes),
                &RelativePath::new(".teamtype/history"),
            );
        }
        if has_files {
            document.set_file(
                Content::String("local changes".into()),
                &RelativePath::new("local.txt"),
            );
            std::fs::write(base_dir.join("local.txt"), "local changes")?;
        }
        std::fs::write(base_dir.join(".teamtypev/doc"), document.save())?;
        std::fs::write(base_dir.join(".teamtypev/joined"), "joined")?;
        Ok(())
    }

    fn actor(base_dir: &std::path::Path, is_host: bool) -> SyncActor {
        let config = AppConfig {
            base_dir: base_dir.into(),
            ..AppConfig::default()
        };
        SyncActor::new(
            DocumentActorHandle::new(&config, false, is_host).expect("starts"),
            Box::new(UnusedConnection),
            true,
        )
    }

    /// A connection to a peer that holds `document`. Reports each cursor it gets, and whether the
    /// peer had the changes that the cursor names by then.
    struct PeerWithDocument {
        document: Document,
        state: AutomergeSyncState,
        replies: std::collections::VecDeque<PeerMessage>,
        cursors: tokio::sync::mpsc::UnboundedSender<(usize, bool)>,
    }

    #[async_trait]
    impl Connection<PeerMessage> for PeerWithDocument {
        async fn send(&mut self, message: PeerMessage) -> Result<()> {
            // Lets edits and cursors queue up meanwhile.
            tokio::time::sleep(std::time::Duration::from_millis(1)).await;
            match message {
                PeerMessage::Sync(bytes) => {
                    let message = AutomergeSyncMessage::decode(&bytes)?;
                    self.document
                        .try_receive_sync_message_log_patches(message, &mut self.state)?;
                    let reply = self.document.generate_sync_message(&mut self.state);
                    self.replies
                        .extend(reply.map(|reply| PeerMessage::Sync(reply.encode())));
                }
                PeerMessage::Ephemeral(cursor) => {
                    let heads = cursor.cursor_state.name.context("the heads")?;
                    let heads = heads
                        .split(' ')
                        .map(str::parse)
                        .collect::<Result<Vec<_>, _>>()?;
                    self.cursors
                        .send((cursor.sequence_number, self.document.has_changes(&heads)))?;
                }
                _ => {}
            }
            Ok(())
        }

        async fn next(&mut self) -> Result<PeerMessage> {
            match self.replies.pop_front() {
                Some(reply) => Ok(reply),
                None => std::future::pending().await,
            }
        }
    }

    /// A cursor that arrived before the last typed letters stayed inside the finished word.
    #[tokio::test]
    async fn the_text_is_sent_before_the_cursor_that_stands_in_it() -> Result<()> {
        const N_MOVES: usize = 200;
        let directory = tempfile::tempdir()?;
        fixture(directory.path(), Some("history"), true)?;
        std::fs::write(directory.path().join("text"), "text")?;
        let mut syncer = actor(directory.path(), true);
        let (cursors, mut received) = tokio::sync::mpsc::unbounded_channel();
        syncer.connection = Box::new(PeerWithDocument {
            document: Document::default(),
            state: AutomergeSyncState::new(),
            replies: std::collections::VecDeque::new(),
            cursors,
        });
        let document = syncer.document_handle.clone();
        let sync = tokio::spawn(syncer.run());
        // Waits until the file is shared.
        document.git_heads().await;
        for n in 1..=N_MOVES {
            document.send_message(DocMessage::RandomEdit).await;
            let heads = document.git_heads().await;
            let heads: Vec<String> = heads.iter().map(ToString::to_string).collect();
            document
                .send_message(DocMessage::ReceiveEphemeral(EphemeralMessage {
                    cursor_id: "typist".into(),
                    sequence_number: n,
                    cursor_state: CursorState {
                        name: Some(heads.join(" ")),
                        file_path: RelativePath::new("text"),
                        ranges: vec![],
                    },
                }))
                .await;
        }
        let timeout = std::time::Duration::from_secs(20);
        loop {
            let cursor = tokio::time::timeout(timeout, received.recv()).await?;
            let (n, had_text) = cursor.context("sync ended")?;
            assert!(had_text, "cursor {n} was sent before its text");
            if n == N_MOVES {
                break;
            }
        }
        sync.abort();
        Ok(())
    }

    /// A web guest or any other peer that connects to a joiner must not make it drop its history.
    #[tokio::test]
    async fn peers_that_connected_to_us_cannot_end_our_history() -> Result<()> {
        let directory = tempfile::tempdir()?;
        fixture(directory.path(), Some("old"), true)?;
        let mut syncer = actor(directory.path(), false);
        syncer.dialed = false;
        let refused = syncer
            .receive_peer_message(PeerMessage::Hello("new".into()))
            .await;
        assert!(refused.is_err());
        let (history, has_files) = syncer.document_handle.history_id().await;
        assert_eq!((history.as_deref(), has_files), (Some("old"), true));
        assert!(directory.path().join(".teamtypev/doc").exists());
        Ok(())
    }

    #[tokio::test]
    async fn compatible_history_and_hosts_keep_local_state() -> Result<()> {
        for (is_host, history, has_files, remote) in [
            (false, Some("same"), true, "same"),
            (false, None, false, "new"),
            (false, Some("old"), true, ""),
            (true, Some("old"), true, "new"),
        ] {
            let directory = tempfile::tempdir()?;
            fixture(directory.path(), history, has_files)?;
            let mut syncer = actor(directory.path(), is_host);
            let before = syncer.document_handle.history_id().await;
            syncer.receive_peer_message(PeerMessage::Heartbeat).await?;
            syncer.check_history(remote).await?;
            assert_eq!(syncer.document_handle.history_id().await, before);
            assert!(directory.path().join(".teamtypev/doc").exists());
            assert!(directory.path().join(".teamtypev/joined").exists());
        }
        Ok(())
    }

    /// Whether the next join asks before it replaces the files here depends on this note alone. It
    /// was once written when the connection stood, by another task than this one, and so at times
    /// after the history was refused.
    #[tokio::test]
    async fn only_a_compared_history_notes_that_the_directory_joined() -> Result<()> {
        for (is_host, dialed, history, remote, notes) in [
            (false, true, Some("same"), "same", true),
            (false, true, None, "new", true),
            (false, true, Some("old"), "", true),
            (false, false, Some("same"), "same", false),
            (false, false, Some("old"), "new", false),
            (true, true, Some("old"), "new", false),
        ] {
            let directory = tempfile::tempdir()?;
            fixture(directory.path(), history, history.is_some())?;
            let marker = directory.path().join(JOINED_MARKER);
            std::fs::remove_file(&marker)?;
            let mut syncer = actor(directory.path(), is_host);
            syncer.dialed = dialed;
            assert!(!marker.exists(), "a connection alone is no reason");
            let _ = syncer
                .receive_peer_message(PeerMessage::Hello(remote.into()))
                .await;
            assert_eq!(
                marker.exists(),
                notes,
                "{is_host} {dialed} {history:?} {remote}"
            );
        }
        Ok(())
    }

    #[test]
    fn incompatible_history_refuses_without_overwriting_local_files() -> Result<()> {
        for history in [Some("old"), None] {
            let directory = tempfile::tempdir()?;
            fixture(directory.path(), history, true)?;
            let output = Command::new(std::env::current_exe()?)
                .args([
                    "--exact",
                    "peer::sync::tests::history_refusal_child",
                    "--nocapture",
                ])
                .env("TEAMTYPEV_HISTORY_REFUSAL_TEST_DIR", directory.path())
                .output()?;
            assert_eq!(
                output.status.code(),
                Some(1),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(!directory.path().join(".teamtypev/doc/store").exists());
            assert!(!directory.path().join(".teamtypev/joined").exists());
            assert_eq!(
                std::fs::read_to_string(directory.path().join("local.txt"))?,
                "local changes"
            );
        }
        Ok(())
    }

    #[tokio::test]
    async fn history_refusal_child() -> Result<()> {
        let Some(directory) = std::env::var_os("TEAMTYPEV_HISTORY_REFUSAL_TEST_DIR") else {
            return Ok(());
        };
        actor(std::path::Path::new(&directory), false)
            .check_history("new")
            .await?;
        anyhow::bail!("History mismatch did not terminate the joiner")
    }
}
