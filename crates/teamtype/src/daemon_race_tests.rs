// SPDX-License-Identifier: AGPL-3.0-or-later

// Randomized interleavings of several peers, each with a daemon actor, a directory and editor
// clients, with in-flight messages in every direction. Editor clients follow the VS Code
// plugin's revision rules. After everything is delivered, all copies of every file must agree.

use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::collections::VecDeque;

use crate::editor_protocol::JSONRPCId;
use crate::document::Content;
use crate::types::{EditorTextDelta, EditorTextOp, Position, Range};
use crate::trash;

/// Another program inserts `token` somewhere in the file (or creates the file with it): like a
/// user's editor, it reads the file and writes it back with its change.
fn outside_insert(file: &Path, token: char, at: usize) {
    let old = std::fs::read_to_string(file).unwrap_or_default();
    let at = at % (old.chars().count() + 1);
    let new: String = old.chars().take(at).chain([token]).chain(old.chars().skip(at)).collect();
    std::fs::write(file, new).expect("the other program writes the file");
}

/// Applies simultaneous edits (all ranges refer to the original text), like an editor does.
fn apply_editor_delta(text: &str, delta: &EditorTextDelta) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut ops: Vec<(usize, usize, &str)> = delta
        .0
        .iter()
        .map(|op| {
            let (start, len) = op.range.as_relative(text).expect("range fits the editor buffer");
            (start, len, op.replacement.as_str())
        })
        .collect();
    ops.sort_by_key(|(start, _, _)| *start);
    let mut out = String::new();
    let mut at = 0;
    for (start, len, replacement) in ops {
        assert!(start >= at, "overlapping edits");
        out.extend(&chars[at..start]);
        out.push_str(replacement);
        at = start + len;
    }
    out.extend(&chars[at..]);
    out
}

/// The char index of the start of the line holding char index `at`.
fn line_start(text: &str, at: usize) -> usize {
    let before: Vec<char> = text.chars().take(at).collect();
    before.iter().rposition(|c| *c == '\n').map_or(0, |i| i + 1)
}

/// Whether every range of `delta` lies in `text`.
fn fits_buffer(text: &str, delta: &EditorTextDelta) -> bool {
    delta.0.iter().all(|op| op.range.as_relative(text).is_ok())
}

/// The URI an editor plugin sends: every byte but `/` and unreserved characters percent-escaped
/// (what Neovim's `vim.uri_from_bufnr` gives, with lowercase hex).
fn plugin_uri(path: &AbsolutePath) -> String {
    use std::os::unix::ffi::OsStrExt;
    let escaped: String = Path::new(path.as_ref() as &Path)
        .as_os_str()
        .as_bytes()
        .iter()
        .map(|&b| match b {
            b'/' | b'-' | b'.' | b'_' | b'~' => (b as char).to_string(),
            _ if b.is_ascii_alphanumeric() => (b as char).to_string(),
            _ => format!("%{b:02x}"),
        })
        .collect();
    format!("file://{escaped}")
}

struct EditorClient {
    uri: String,
    reader: EditorReader,
    buffer: String,
    /// The latest text that the daemon surely had: the base for reconnecting.
    acked: String,
    /// Edits not known to have reached the daemon: the request, and the buffer right after it.
    unanswered: VecDeque<(usize, String)>,
    /// Daemon edits applied / edits sent, as in the plugin's `Revision`.
    rev_daemon: usize,
    rev_editor: usize,
    inbox: VecDeque<OutgoingMessage>,
    to_daemon: VecDeque<(usize, usize, EditorTextDelta)>,
    next_request: usize,
}

struct Peer {
    dir: TempDir,
    actor: DocumentActor,
    editors: [Option<EditorClient>; 2],
    /// Watcher events not yet delivered.
    watcher: VecDeque<WatcherEventType>,
    /// A forwarded Git command is running: the daemon defers writes and rescans.
    git: bool,
}

impl EditorClient {
    fn type_edit(&mut self, delta: EditorTextDelta) {
        self.buffer = apply_editor_delta(&self.buffer, &delta);
        self.unanswered.push_back((self.next_request, self.buffer.clone()));
        self.to_daemon.push_back((self.next_request, self.rev_daemon, delta));
        self.next_request += 1;
        self.rev_editor += 1;
    }

    /// The daemon disconnected the editor, which has read everything that came before that.
    fn is_disconnected(&self) -> bool {
        self.inbox.is_empty() && self.reader.disconnected
    }
}

/// What one daemon sent another on their ordered connection.
enum PeerWire {
    Text(AutomergeSyncMessage),
    Cursor(EphemeralMessage),
}

/// Insert-only editing with one fresh character per edit, so that a lost or duplicated edit is
/// visible in the final text. See `World::check_tokens`.
#[derive(Default)]
struct Tokens {
    next: u32,
    inserted: Vec<char>,
    /// Typed in an editor but not yet saved when its daemon was killed: allowed to be lost.
    lost_with_the_editor: HashSet<char>,
    /// Typed in an editor of this peer, whether or not it reached the daemon.
    from_editors: HashMap<char, usize>,
    /// In an edit that the daemon answered with success.
    answered: HashSet<char>,
}

impl Tokens {
    fn fresh(&mut self) -> char {
        // CJK ideographs share no characters with the file's initial text or with each other,
        // so a diff never aligns one edit with another.
        let token = char::from_u32(0x4E00 + self.next).expect("a valid character");
        self.next += 1;
        self.inserted.push(token);
        token
    }
}

/// A fault armed in `sandbox::fault`.
#[derive(Clone)]
enum Armed {
    Failure,
    Crash,
    /// Another program writes this character into the file.
    Outside(char),
}

#[expect(clippy::struct_excessive_bools)]
struct World {
    tokens: Option<Tokens>,
    /// Daemons keep their documents on disk and may be killed and restarted.
    persist: bool,
    /// Forwarded Git commands start and end, and saving the document fails for a while.
    faults: bool,
    /// Editors also send arbitrary protocol messages. See `hostile_message`.
    hostile: bool,
    /// Changes of one daemon's disk fail at a random point, or the daemon dies there: the peer
    /// armed, and whether the fault is a crash.
    armed_peer: Option<(usize, Armed)>,
    io_faults: bool,
    /// The faults go off at any point of a daemon's disk access (also between the system calls
    /// of one change, and while a killed daemon starts again), and one kind of fault is another
    /// program writing the file at that very point.
    any_point_faults: bool,
    /// Files are only created on disk, never rewritten there: a rewrite is merged into a text
    /// from the difference between two texts, which can repeat a character when that text was
    /// replaced by a peer's meanwhile.
    creations_only: bool,
    /// With tokens, each is a line of its own (as Git merges lines), never inside a line.
    line_tokens: bool,
    /// How often each daemon was killed and restarted.
    restarts: Vec<u32>,
    peers: Vec<Peer>,
    states: Vec<Vec<SyncState>>,
    wire: Vec<Vec<VecDeque<PeerWire>>>,
    /// `connections[i][j]`: daemon `i` is connected to daemon `j`.
    connections: Vec<Vec<Option<oneshot::Receiver<()>>>>,
    /// Cursors move too. See `move_cursor`.
    cursors: bool,
    n_cursor_moves: usize,
    /// See `AppConfig`.
    max_waiting_bytes: Option<usize>,
    rng: StdRng,
    path: RelativePath,
    name: String,
    trace: Vec<String>,
    disk_writes: bool,
    replace: bool,
    unsettled: bool,
    verbose: bool,
    violation: Option<String>,
}

/// The texts of all files, one after the other.
fn all_texts(document: &Document) -> String {
    let texts = document.files().into_iter().filter_map(|file| match document.current_file_content(&file) {
        Some(Content::String(text)) => Some(text.clone()),
        _ => None,
    });
    texts.collect()
}

fn peer_actor(dir: &TempDir, is_host: bool) -> DocumentActor {
    peer_actor_with(dir, is_host, true, false)
}

/// A daemon actor over `dir`. With `init`, it starts from the files in `dir`; otherwise, as after a
/// restart, from the document it saved there (`persist`).
fn peer_actor_with(dir: &TempDir, is_host: bool, init: bool, persist: bool) -> DocumentActor {
    let (_tx, rx) = mpsc::channel(1);
    let (ping, _r) = broadcast::channel::<()>(1);
    DocumentActor::new(
        rx,
        ping,
        AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..Default::default()
        },
        init,
        is_host,
        persist,
    )
}

impl World {
    async fn new(seed: u64, peers: usize) -> Self {
        Self::named(seed, peers, "a").await
    }

    /// Like `new`, with the one shared file called `name`.
    async fn named(seed: u64, peers: usize, name: &str) -> Self {
        Self::with(seed, peers, name, true, false).await
    }

    /// Like `named`. With `initial_file`, peer 0 starts with the file; without, nobody has it.
    /// With `persist`, daemons keep their documents on disk, so they can be killed and restarted.
    async fn with(seed: u64, peers: usize, name: &str, initial_file: bool, persist: bool) -> Self {
        let path = RelativePath::new(name);
        let mut ps = vec![];
        for i in 0..peers {
            let dir = tempdir().unwrap();
            // Which of several concurrently created objects wins depends on the actor ids: make
            // them follow from the seed, so that a failing seed fails again.
            let actor_id = format!(
                "{:08x}{i:08x}",
                seed.wrapping_mul(0x9E37_79B9).wrapping_add(i as u64 * 0x85EB_CA6B) & 0xFFFF_FFFF
            );
            if persist {
                std::fs::create_dir(dir.path().join(".teamtypev")).unwrap();
                let here = std::fs::canonicalize(dir.path()).unwrap();
                std::fs::write(dir.path().join(".teamtypev/marker-id"), format!("{actor_id}\n{}", here.display())).unwrap();
            }
            if i == 0 && initial_file {
                std::fs::write(dir.path().join(name), "one\ntwo\nthree\n").unwrap();
            }
            let mut actor = peer_actor_with(&dir, i == 0, true, persist);
            if !persist {
                actor.crdt_doc.set_actor_from_hex(&actor_id);
            }
            ps.push(Peer {
                dir,
                actor,
                editors: [None, None],
                watcher: VecDeque::new(),
                git: false,
            });
        }
        let mut w = Self {
            states: vec![],
            wire: vec![],
            connections: vec![],
            cursors: false,
            n_cursor_moves: 0,
            max_waiting_bytes: None,
            peers: ps,
            tokens: None,
            persist,
            faults: false,
            hostile: false,
            armed_peer: None,
            io_faults: false,
            any_point_faults: false,
            creations_only: false,
            line_tokens: false,
            restarts: vec![0; peers],
            rng: StdRng::seed_from_u64(seed),
            path,
            name: name.to_string(),
            trace: vec![],
            disk_writes: false,
            replace: false,
            unsettled: false,
            verbose: false,
            violation: None,
        };
        w.set_up_connections();
        w.sync_all().await;
        // A joined peer that dies before it ever saved its document starts a new join and takes
        // the sharer's files; every peer here has joined.
        for peer in &mut w.peers {
            if persist {
                peer.actor.persist().unwrap();
            }
        }
        w
    }

    /// Records the first moment a daemon's file cache stops matching its CRDT.
    fn verify_cache(&mut self, after: &str) {
        if self.violation.is_some() {
            return;
        }
        for p in 0..self.peers.len() {
            let actor = &mut self.peers[p].actor;
            let cache = actor.current_file_content(&self.path).cloned();
            let real = Document::load(&actor.crdt_doc.save_copy())
                .current_file_content(&self.path)
                .cloned();
            if cache != real {
                self.violation = Some(format!(
                    "after {after}: peer {p} cache {cache:?} != crdt {real:?}"
                ));
                return;
            }
        }
    }

    /// Every daemon starts a connection to every other.
    fn set_up_connections(&mut self) {
        let n = self.peers.len();
        self.states = vec![vec![SyncState::new(); n]; n];
        self.wire = repeat_with(|| repeat_with(VecDeque::new).take(n).collect()).take(n).collect();
        self.connections = repeat_with(|| repeat_with(|| None).take(n).collect()).take(n).collect();
        for p in 0..n {
            self.connect_daemon(p);
        }
    }

    /// Daemon `p` and the others start a new connection to each other.
    fn connect_daemon(&mut self, p: usize) {
        for q in (0..self.peers.len()).filter(|q| *q != p) {
            for (i, j) in [(p, q), (q, p)] {
                self.wire[i][j].clear();
                self.states[i][j] = SyncState::new();
                let (outbox, alive) = PeerOutbox::new();
                self.peers[i].actor.handle_message(DocMessage::NewPeer(j, outbox));
                self.connections[i][j] = Some(alive);
            }
        }
    }

    /// The cursor of a user of daemon `p` moves. Its name is what the document held by then.
    fn move_cursor(&mut self, p: usize) {
        self.n_cursor_moves += 1;
        let heads = self.peers[p].actor.get_heads();
        let heads: Vec<String> = heads.iter().map(ToString::to_string).collect();
        self.trace.push(format!("cursor {p} number {}", self.n_cursor_moves));
        self.peers[p].actor.handle_message(DocMessage::ReceiveEphemeral(EphemeralMessage {
            cursor_id: p.to_string(),
            sequence_number: self.n_cursor_moves,
            cursor_state: CursorState {
                name: Some(heads.join(" ")),
                file_path: self.path.clone(),
                ranges: vec![],
            },
        }));
    }

    async fn gen_sync(&mut self, i: usize, j: usize) {
        let (tx, rx) = oneshot::channel();
        let state = std::mem::replace(&mut self.states[i][j], SyncState::new());
        self.peers[i]
            .actor
            .handle_message(DocMessage::GenerateSyncMessage {
                peer_id: j,
                state,
                response_tx: tx,
            });
        let (state, text, cursors) = rx.await.unwrap();
        self.states[i][j] = state;
        self.wire[i][j].extend(text.map(PeerWire::Text));
        self.wire[i][j].extend(cursors.into_iter().map(PeerWire::Cursor));
    }

    async fn deliver(&mut self, i: usize, j: usize) {
        let message = match self.wire[i][j].pop_front() {
            None => return,
            Some(PeerWire::Text(message)) => message,
            Some(PeerWire::Cursor(cursor)) => {
                let text = cursor.cursor_state.name.as_deref().unwrap_or_default();
                let heads: Vec<ChangeHash> = text.split_whitespace().map(|head| head.parse().unwrap()).collect();
                if !self.peers[j].actor.crdt_doc.has_changes(&heads) {
                    self.violation.get_or_insert_with(|| format!(
                        "cursor {} came from {i} to {j} before its text",
                        cursor.sequence_number
                    ));
                }
                self.peers[j].actor.handle_message(DocMessage::ReceiveEphemeral(cursor));
                return;
            }
        };
        let (tx, rx) = oneshot::channel();
        let h0 = self.peers[j].actor.crdt_doc.get_heads().len();
        let c0 = self.peers[j].actor.current_file_content(&self.path).cloned();
        let state = std::mem::replace(&mut self.states[j][i], SyncState::new());
        self.peers[j]
            .actor
            .handle_message(DocMessage::ReceiveSyncMessage {
                message,
                state,
                response_tx: tx,
            });
        self.states[j][i] = rx.await.unwrap();
        self.verify_cache(&format!("deliver {i}->{j}"));
        if self.verbose {
            let c1 = self.peers[j].actor.current_file_content(&self.path).cloned();
            let h1 = self.peers[j].actor.crdt_doc.get_heads();
            self.trace.push(format!("  deliver {i}->{j}: heads {h0}->{} {:?} crdt {c0:?} -> {c1:?}", h1.len(), &h1[0].to_string()[..6]));
        }
    }

    async fn sync_all(&mut self) {
        self.sync_all_rounds(200).await;
    }

    async fn sync_all_rounds(&mut self, rounds: usize) {
        let n = self.peers.len();
        for _ in 0..rounds {
            let mut idle = true;
            for i in 0..n {
                for j in 0..n {
                    if i == j {
                        continue;
                    }
                    self.gen_sync(i, j).await;
                    if !self.wire[i][j].is_empty() {
                        idle = false;
                        self.deliver(i, j).await;
                    }
                }
            }
            if idle {
                return;
            }
        }
        if rounds > 1 {
            self.unsettled = true;
        }
    }

    fn pull(&mut self, p: usize, e: usize) {
        let Peer { actor, editors, .. } = &mut self.peers[p];
        let Some(ed) = editors[e].as_mut() else {
            return;
        };
        let was_disconnected = ed.reader.disconnected;
        for message in received(actor, &mut ed.reader) {
            if let OutgoingMessage::Response(JSONRPCResponse::RequestSuccess { .. })
            | OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit { .. }) = message
            {
                ed.inbox.push_back(message);
            }
        }
        if ed.reader.disconnected && !was_disconnected {
            self.trace.push(format!("daemon {p} disconnected {e}"));
        }
    }

    /// An editor that the daemon disconnected connects again, as the VS Code plugin does: it opens
    /// the file with the last text that the daemon surely had, and sends what was typed since.
    fn reconnect_if_disconnected(&mut self, p: usize, e: usize) -> bool {
        self.pull(p, e);
        if !self.peers[p].editors[e].as_ref().is_some_and(EditorClient::is_disconnected) {
            return false;
        }
        let old = self.peers[p].editors[e].take().expect("checked above");
        self.trace.push(format!("reconnect {p}.{e}: base {:?} buffer {:?}", old.acked, old.buffer));
        if !self.open_editor_with(p, e, old.acked.clone()) {
            // It keeps its text and tries again later.
            self.peers[p].editors[e] = Some(old);
            return false;
        }
        // Editing only inserts characters that the text lacks: the changes are what `acked` lacks,
        // each an edit of its own. From the last one, so that the positions hold.
        let mut typed = vec![];
        let mut delta = TextDelta::default();
        let mut acked = old.acked.chars().peekable();
        for c in old.buffer.chars() {
            if acked.next_if_eq(&c).is_none() {
                let mut insertion = delta.clone();
                insertion.insert(&c.to_string());
                typed.push(EditorTextDelta::try_from_delta(insertion, &old.acked).unwrap());
            } else {
                delta.retain(1);
            }
        }
        assert_eq!(acked.next(), None, "the editor deleted text");
        let editor = self.peers[p].editors[e].as_mut().expect("opened");
        for delta in typed.into_iter().rev() {
            editor.type_edit(delta);
        }
        true
    }

    async fn open_editor(&mut self, p: usize, e: usize) {
        if self.peers[p].editors[e].is_some() || !self.peers[p].dir.path().join(&self.name).exists() {
            return;
        }
        // The editor reads the file, then opens it. As in the plugin, it opens with the content
        // it read.
        let content = std::fs::read_to_string(self.peers[p].dir.path().join(&self.name))
            .unwrap_or_default();
        self.open_editor_with(p, e, content);
    }

    fn open_editor_with(&mut self, p: usize, e: usize, content: String) -> bool {
        let path = self.path.clone();
        let actor = &mut self.peers[p].actor;
        let uri = plugin_uri(&actor.absolute_path_for_file_path(&path));
        actor.app_config.max_waiting_bytes = self.max_waiting_bytes;
        let mut reader = connect_test_editor(actor, e + 1);
        // The cursors that a new editor is told; `max_waiting_bytes` may be too small for more.
        received(actor, &mut reader);
        self.trace.push(format!("open {p} with {content:?}"));
        let id = 0;
        self.peers[p]
            .actor
            .handle_message(DocMessage::FromEditor(
                e + 1,
                IncomingMessage::Request {
                    id: JSONRPCId::Usize(id),
                    payload: EditorProtocolMessageFromEditor::Open {
                        uri: uri.clone(),
                        content: content.clone(),
                        saves_file: false,
                        daemon_writes: true,
                        session: None,
                    },
                },
            ));
        let connection = self.peers[p].actor.editor_connections.get(&(e + 1));
        if !connection.is_some_and(|connection| connection.owns(&self.path)) {
            // The daemon refused (it could not look at the file): the plugin does not share the
            // buffer.
            self.trace.push("the open failed".to_owned());
            self.peers[p].actor.handle_message(DocMessage::CloseEditorConnection(e + 1));
            return false;
        }
        self.peers[p].editors[e] = Some(EditorClient {
            uri,
            reader,
            buffer: content.clone(),
            acked: content,
            unanswered: VecDeque::new(),
            rev_daemon: 0,
            rev_editor: 0,
            inbox: VecDeque::new(),
            to_daemon: VecDeque::new(),
            next_request: 1,
        });
        // Messages sent while handling the open belong to the new editor.
        self.pull(p, e);
        true
    }

    fn random_text(&mut self) -> String {
        let n = self.rng.random_range(0..4);
        self.random_chars(n)
    }

    fn random_chars(&mut self, n: usize) -> String {
        if let Some(tokens) = &mut self.tokens {
            return tokens.fresh().to_string();
        }
        repeat_with(|| ["x", "y", "\n", "é", "🥕"][self.rng.random_range(0..5)])
            .take(n)
            .collect()
    }

    fn local_edit(&mut self, p: usize, e: usize) {
        let Some(len) = self.peers[p]
            .editors[e]
            .as_ref()
            .map(|ed| ed.buffer.chars().count())
        else {
            return;
        };
        let at = self.rng.random_range(0..=len);
        let at = match &self.peers[p].editors[e] {
            Some(ed) if self.line_tokens => line_start(&ed.buffer, at),
            _ => at,
        };
        let del = self.rng.random_range(0..=(len - at).min(3));
        let del = if self.tokens.is_some() { 0 } else { del };
        let n = self.rng.random_range(0..4);
        let mut ins = self.random_chars(n);
        if let Some(tokens) = &mut self.tokens {
            tokens.from_editors.extend(ins.chars().map(|token| (token, p)));
        }
        if self.line_tokens {
            ins.push('\n');
        }
        let ed = self.peers[p].editors[e].as_mut().expect("checked above");
        let mut delta = TextDelta::default();
        delta.retain(at);
        if del > 0 {
            delta.delete(del);
        } else {
            delta.insert(&ins);
        }
        let mut ed_delta = EditorTextDelta::try_from_delta(delta, &ed.buffer).unwrap();
        if del > 0 {
            ed_delta.0[0].replacement = ins.clone();
        }
        ed.type_edit(ed_delta);
        self.trace.push(format!("edit {p} at {at} del {del} ins {ins:?}"));
    }

    async fn send_to_daemon(&mut self, p: usize, e: usize) {
        let Some(ed) = self.peers[p].editors[e].as_mut() else {
            return;
        };
        let Some((id, revision, delta)) = ed.to_daemon.pop_front() else {
            return;
        };
        let uri = ed.uri.clone();
        self.trace.push(format!(
            "deliver edit {p}.{e} rev {revision}: {:?}",
            delta.0.iter().map(|op| op.replacement.as_str()).collect::<Vec<_>>()
        ));
        self.peers[p]
            .actor
            .handle_message(DocMessage::FromEditor(
                e + 1,
                IncomingMessage::Request {
                    id: JSONRPCId::Usize(id),
                    payload: EditorProtocolMessageFromEditor::Edit {
                        uri,
                        revision,
                        delta,
                        session: None,
                        n: None,
                    },
                },
            ));
    }

    async fn apply_one_inbox(&mut self, p: usize, e: usize) {
        let Some(ed) = self.peers[p].editors[e].as_mut() else {
            return;
        };
        let (revision, delta) = match ed.inbox.pop_front() {
            Some(OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit {
                revision,
                delta,
                ..
            })) => (revision, delta),
            Some(OutgoingMessage::Response(JSONRPCResponse::RequestSuccess {
                id: JSONRPCId::Usize(answered),
                ..
            })) => {
                while let Some((_, text)) = ed.unanswered.pop_front_if(|(id, _)| *id <= answered) {
                    if let Some(tokens) = &mut self.tokens {
                        tokens.answered.extend(text.chars().filter(|c| tokens.from_editors.contains_key(c)));
                    }
                    ed.acked = text;
                }
                return;
            }
            _ => return,
        };
        if revision != ed.rev_editor {
            self.trace.push(format!("editor {p} ignores rev {revision}"));
            return;
        }
        if self.hostile && !fits_buffer(&ed.buffer, &delta) {
            // Hostile messages made this editor's buffer differ from the daemon's text; a plugin
            // that cannot apply an edit disconnects, and reconnects later.
            self.trace.push(format!("editor {p}.{e} cannot apply rev {revision}: disconnects"));
            self.peers[p].editors[e] = None;
            self.peers[p].actor.handle_message(DocMessage::CloseEditorConnection(e + 1));
            return;
        }
        ed.buffer = apply_editor_delta(&ed.buffer, &delta);
        ed.rev_daemon += 1;
        ed.acked.clone_from(&ed.buffer);
        ed.unanswered.clear();
        self.trace.push(format!("editor {p} applies rev {revision}"));
    }

    async fn disk_write(&mut self, p: usize) {
        let text = self.random_text();
        let file = self.peers[p].dir.path().join(&self.name);
        let old = std::fs::read_to_string(&file).unwrap_or_default();
        let new = if self.tokens.is_some() {
            // Like a user's editor saving: the token lands anywhere in the file.
            let at = self.rng.random_range(0..=old.chars().count());
            let (at, text) = if self.line_tokens {
                (line_start(&old, at), format!("{text}\n"))
            } else {
                (at, text)
            };
            let (before, after): (String, String) = (
                old.chars().take(at).collect(),
                old.chars().skip(at).collect(),
            );
            format!("{before}{text}{after}")
        } else if self.rng.random_bool(0.5) {
            format!("{old}{text}")
        } else {
            format!("{text}{old}")
        };
        std::fs::write(&file, &new).unwrap();
        self.trace.push(format!("disk write {p}: {new:?}"));
        self.peers[p].watcher.push_back(WatcherEventType::Changed);
    }

    fn disk_remove(&mut self, p: usize) {
        let file = self.peers[p].dir.path().join(&self.name);
        if std::fs::remove_file(&file).is_ok() {
            self.trace.push(format!("disk remove {p}"));
            self.peers[p].watcher.push_back(WatcherEventType::Removed);
        }
    }

    fn disk_create(&mut self, p: usize) {
        let file = self.peers[p].dir.path().join(&self.name);
        if !file.exists() {
            let text = self.random_text();
            self.trace.push(format!("disk create {p}: {text:?}"));
            std::fs::write(&file, text).unwrap();
            self.peers[p].watcher.push_back(WatcherEventType::Created);
        }
    }

    /// The file is deleted and written again, as an editor-less tool or `git checkout` does:
    /// the daemon sees the removal first, so the shared file gets a new text (or bytes) object.
    async fn disk_replace(&mut self, p: usize, binary: bool) {
        let file = self.peers[p].dir.path().join("a");
        if std::fs::remove_file(&file).is_ok() {
            self.fire(p, WatcherEventType::Removed).await;
        }
        let content: Vec<u8> = if binary {
            vec![0xff, 0xfe, self.rng.random_range(0..=255)]
        } else {
            self.random_text().into_bytes()
        };
        self.trace.push(format!("replace {p} with {content:?}"));
        std::fs::write(&file, content).unwrap();
        if self.rng.random_bool(0.7) {
            self.fire(p, WatcherEventType::Created).await;
        } else {
            self.peers[p].watcher.push_back(WatcherEventType::Created);
        }
    }

    async fn fire(&mut self, p: usize, event_type: WatcherEventType) {
        let file_path = self.peers[p].dir.path().join("a");
        self.peers[p]
            .actor
            .handle_message(DocMessage::FromWatcher(WatcherEvent {
                file_path,
                event_type,
            }));
        self.verify_cache("fire");
    }

    async fn close_editor(&mut self, p: usize, e: usize) {
        // The editor's stream is ordered: its edits reach the daemon before the close does. If the
        // daemon disconnects the editor before that, it reconnects and sends them again.
        while self.tokens.is_some() {
            self.pull(p, e);
            let Some(ed) = &self.peers[p].editors[e] else {
                return;
            };
            if ed.reader.disconnected {
                while self.peers[p].editors[e].as_ref().is_some_and(|ed| !ed.inbox.is_empty()) {
                    self.apply_one_inbox(p, e).await;
                }
                if !self.reconnect_if_disconnected(p, e) {
                    return;
                }
            } else if !self.peers[p].actor.editor_connections.contains_key(&(e + 1)) {
                // Not told yet, as saving fails: the user does not close the file either.
                return;
            } else if ed.to_daemon.is_empty() {
                break;
            } else {
                self.send_to_daemon(p, e).await;
            }
        }
        let Some(ed) = self.peers[p].editors[e].take() else {
            return;
        };
        self.trace.push(format!("close {p}"));
        self.peers[p]
            .actor
            .handle_message(DocMessage::FromEditor(
                e + 1,
                IncomingMessage::Request {
                    id: JSONRPCId::Usize(9999),
                    payload: EditorProtocolMessageFromEditor::Close { uri: ed.uri },
                },
            ));
        self.peers[p].actor.handle_message(DocMessage::CloseEditorConnection(e + 1));
    }

    async fn watcher(&mut self, p: usize) {
        let Some(kind) = self.peers[p].watcher.pop_front() else {
            return;
        };
        let file_path = self.peers[p].dir.path().join(&self.name);
        self.trace.push(format!("watcher {p}"));
        self.peers[p]
            .actor
            .handle_message(DocMessage::FromWatcher(WatcherEvent {
                file_path,
                event_type: kind,
            }));
        self.verify_cache("watcher");
    }

    /// Kills daemon `p` and starts a new one on its directory, as after a crash. With `mid_write`,
    /// the daemon is killed at the moment it would replace a file with a peer's change, after
    /// saving its document.
    async fn kill_restart(&mut self, p: usize, mid_write: bool) {
        self.trace.push(format!("kill {p} mid_write {mid_write}"));
        self.restarts[p] += 1;
        if mid_write {
            KILL_BEFORE_SWAP.with(|kill| kill.set(true));
            for q in (0..self.peers.len()).filter(|q| *q != p) {
                if !self.wire[q][p].is_empty() {
                    self.deliver(q, p).await;
                    break;
                }
            }
            self.watcher(p).await;
            KILL_BEFORE_SWAP.with(|kill| kill.set(false));
        }
        if self.tokens.is_some() {
            // Edits that did not reach the daemon, or that it could not save before the process died,
            // are still in the editor's buffer, and it knows that: they were not answered.
            for e in 0..2 {
                self.pull(p, e);
                while let Some(ed) = &self.peers[p].editors[e]
                    && !ed.inbox.is_empty()
                {
                    self.apply_one_inbox(p, e).await;
                }
            }
            let saved = std::fs::read(self.peers[p].dir.path().join(".teamtypev/doc")).unwrap_or_default();
            let saved = all_texts(&Document::try_load(&saved).unwrap_or_default());
            let live = all_texts(&self.peers[p].actor.crdt_doc);
            let typed_here = |tokens: &Tokens, c: &char| tokens.from_editors.get(c) == Some(&p);
            if let Some(tokens) = &mut self.tokens {
                let buffers = self.peers[p].editors.iter().flatten().map(|ed| ed.buffer.as_str());
                let unsaved: HashSet<char> = std::iter::once(live.as_str())
                    .chain(buffers)
                    .flat_map(str::chars)
                    .filter(|c| typed_here(tokens, c) && !saved.contains(*c))
                    .collect();
                // Git may have taken a token off the shared text since then.
                if let Some(token) =
                    unsaved.iter().find(|token| tokens.answered.contains(token) && live.contains(**token))
                {
                    self.violation
                        .get_or_insert_with(|| format!("the edit {token:?} was answered but not saved"));
                }
                // The editors reconnect to the new process, except when an edit was saved and the
                // answer did not get out: only that one would be applied twice.
                for editor in &mut self.peers[p].editors {
                    if let Some(ed) = editor
                        && !ed.buffer.chars().any(|c| {
                            typed_here(tokens, &c) && !ed.acked.contains(c) && saved.contains(c)
                        })
                    {
                        ed.reader.disconnected = true;
                        ed.reader.asked = None;
                    } else {
                        *editor = None;
                    }
                }
                let kept: String =
                    self.peers[p].editors.iter().flatten().map(|ed| ed.buffer.as_str()).collect();
                tokens
                    .lost_with_the_editor
                    .extend(unsaved.into_iter().filter(|c| !kept.contains(*c)));
            }
        } else {
            self.peers[p].editors = [None, None];
        }
        self.peers[p].watcher.clear();
        self.peers[p].git = false;
        // The new process starts on a working disk.
        sandbox::fault::disarm();
        if std::env::var_os("RACE_DEBUG").is_some() {
            let dir = self.peers[p].dir.path().to_path_buf();
            let saved = std::fs::read(dir.join(".teamtypev/doc")).unwrap_or_default();
            let disk = std::fs::read_to_string(dir.join(&self.name)).ok();
            let actor = &mut self.peers[p].actor;
            let pending: Vec<_> = actor
                .read_pending()
                .into_iter()
                .map(|(path, base)| {
                    (path.display().to_string(), base.map(|b| String::from_utf8_lossy(&b).into_owned()))
                })
                .collect();
            let record = actor.disk_content.get(&self.path).map(|b| String::from_utf8_lossy(b).into_owned());
            eprintln!(
                "KILL {p}: live {:?} saved {:?} disk {disk:?} record {record:?} pending {pending:?}",
                actor.current_file_content(&self.path),
                Document::try_load(&saved).unwrap_or_default().current_file_content(&self.path),
            );
        }
        // The new process may die too, anywhere in its recovery, before the one that stays.
        while self.any_point_faults && self.rng.random_range(0..3) == 0 {
            let after = self.rng.random_range(0..60);
            self.trace.push(format!("restart of {p} dies at disk access {after}"));
            sandbox::fault::arm_at_any_point(self.peers[p].dir.path(), after, sandbox::fault::Action::Crash);
            drop(peer_actor_with(&self.peers[p].dir, p == 0, false, true));
            if !sandbox::fault::disarm() {
                self.trace.push("it did not get that far".to_owned());
            }
        }
        self.peers[p].actor = peer_actor_with(&self.peers[p].dir, p == 0, false, true);
        self.connect_daemon(p);
        self.verify_cache("restart");
    }

    /// A forwarded Git command starts on daemon `p` (if no other runs) or ends, as its worker
    /// asks the daemon actor.
    async fn git(&mut self, p: usize, start: bool) {
        let (response_tx, response_rx) = oneshot::channel();
        let message = if start {
            DocMessage::GitStarted {
                heads: vec![],
                defer: true,
                response_tx,
            }
        } else {
            let (finished_tx, finished_rx) = oneshot::channel();
            self.peers[p]
                .actor
                .handle_message(DocMessage::GitFinished {
                    response_tx: finished_tx,
                });
            let _ = finished_rx.await;
            self.peers[p].git = false;
            return;
        };
        self.peers[p].actor.handle_message(message);
        if response_rx.await.is_ok_and(|started| started.unwrap_or(false)) {
            self.peers[p].git = true;
        }
    }

    /// A Git command starts or ends on a random daemon, or saving its document starts or stops
    /// failing. Ending either retries what was deferred, as the daemon's rescan timer does.
    async fn toggle_fault(&mut self) {
        let p = self.rng.random_range(0..self.peers.len());
        if self.rng.random_bool(0.5) {
            let start = !self.peers[p].git;
            self.trace.push(format!("git {} {p}", if start { "starts" } else { "ends" }));
            self.git(p, start).await;
        } else if self.peers[p].actor.persist_successes_left.take().is_some() {
            self.trace.push(format!("saving works again {p}"));
            // The daemon's retry timer.
            self.peers[p].actor.handle_message(DocMessage::RescanFiles);
        } else {
            self.trace.push(format!("saving fails {p}"));
            self.peers[p].actor.persist_successes_left = Some(0);
        }
    }

    /// Every Git command ends and saving works, so that the daemons can settle.
    async fn end_faults(&mut self) {
        self.settle_io_fault().await;
        sandbox::fault::disarm();
        if let (Some((_, Armed::Outside(token))), Some(tokens)) = (self.armed_peer.take(), &mut self.tokens) {
            // Never written.
            tokens.inserted.retain(|inserted| *inserted != token);
        }
        for p in 0..self.peers.len() {
            self.peers[p].actor.persist_successes_left = None;
            if self.peers[p].git {
                self.git(p, false).await;
            }
            self.peers[p].actor.handle_message(DocMessage::RescanFiles);
        }
    }

    /// A message that no plugin should send, to a daemon: bad or hostile URIs, revisions that
    /// never existed, ranges outside the text, messages in any order, from editors that are not
    /// connected. The daemon may refuse it; it must neither crash nor let it break its
    /// invariants.
    async fn hostile_message(&mut self, p: usize, e: usize) {
        let dir = self.peers[p].dir.path().display().to_string();
        let uris = [
            self.peers[p].editors[e].as_ref().map(|ed| ed.uri.clone()).unwrap_or_default(),
            plugin_uri(&self.peers[p].actor.absolute_path_for_file_path(&self.path)),
            format!("file://{dir}/b"),
            format!("file://{dir}/sub/dir/c"),
            format!("file://{dir}/.teamtypev/key"),
            format!("file://{dir}/.teamtypev/doc"),
            format!("file://{dir}/.git/config"),
            format!("file://{dir}/../escape-hostile-sim"),
            format!("file://{dir}/a/../../escape-hostile-sim"),
            "file:///etc/passwd".into(),
            "not a uri".into(),
            "file://".into(),
            format!("file://{dir}/a%00b"),
            format!("file://{dir}/%ff%fe"),
            format!("file://{dir}/"),
            "http://x/y".into(),
            String::new(),
        ];
        let uri = uris[self.rng.random_range(0..uris.len())].clone();
        let mut text = || -> String {
            let n = self.rng.random_range(0..12);
            repeat_with(|| ["x", "\n", "é", "🥕", "\0", "\r\n", " ", "\u{200d}"][self.rng.random_range(0..8)])
                .take(n)
                .collect()
        };
        let content = text();
        let replacement = text();
        let revision = [0, 1, 2, 3, 7, usize::MAX][self.rng.random_range(0..6)];
        let n_ranges = self.rng.random_range(0..3);
        let mut position = || Position {
            line: self.rng.random_range(0..4),
            character: self.rng.random_range(0..10),
        };
        let ranges: Vec<Range> = repeat_with(|| Range { start: position(), end: position() })
            .take(n_ranges)
            .collect();
        let payload = match self.rng.random_range(0..7) {
            0 | 1 => EditorProtocolMessageFromEditor::Open {
                uri,
                content,
                saves_file: self.rng.random_bool(0.3),
                daemon_writes: self.rng.random_bool(0.7),
                session: None,
            },
            2 | 3 => EditorProtocolMessageFromEditor::Edit {
                uri,
                revision,
                delta: EditorTextDelta(
                    ranges
                        .into_iter()
                        .map(|range| EditorTextOp { range, replacement: replacement.clone() })
                        .collect(),
                ),
                session: None,
                n: None,
            },
            4 => EditorProtocolMessageFromEditor::Close { uri },
            5 => EditorProtocolMessageFromEditor::Save { uri },
            _ => EditorProtocolMessageFromEditor::Cursor { uri, ranges },
        };
        self.trace.push(format!("hostile {p}.{e}: {payload:?}"));
        let id = self.rng.random_range(0..3);
        self.peers[p]
            .actor
            .handle_message(DocMessage::FromEditor(
                e + 1,
                IncomingMessage::Request {
                    id: JSONRPCId::Usize(id),
                    payload,
                },
            ));
    }

    /// Arms a failure of a random daemon's `after`th change of the disk from now on.
    fn arm_io_fault(&mut self) {
        let p = self.rng.random_range(0..self.peers.len());
        let after = self.rng.random_range(0..6);
        let crash = self.rng.random_bool(0.6);
        self.trace.push(format!("arm {} at disk change {after} of {p}", if crash { "crash" } else { "failure" }));
        sandbox::fault::arm(self.peers[p].dir.path(), after, crash);
        self.armed_peer = Some((p, if crash { Armed::Crash } else { Armed::Failure }));
    }

    fn arm_fault_at_any_point(&mut self) {
        use sandbox::fault::Action;
        let p = self.rng.random_range(0..self.peers.len());
        let after = self.rng.random_range(0..40);
        let (armed, action) = match self.rng.random_range(0..4) {
            0 => (Armed::Failure, Action::Fail),
            1 => (Armed::Crash, Action::Crash),
            _ => {
                let token = self.tokens.as_mut().expect("a world with tokens").fresh();
                let file = self.peers[p].dir.path().join(&self.name);
                let at = self.rng.random_range(0..1000);
                (Armed::Outside(token), Action::Outside(Box::new(move || outside_insert(&file, token, at))))
            }
        };
        self.trace.push(format!("arm {} at disk access {after} of {p}", match armed {
            Armed::Failure => "failure".to_owned(),
            Armed::Crash => "crash".to_owned(),
            Armed::Outside(token) => format!("outside write of {token:?}"),
        }));
        sandbox::fault::arm_at_any_point(self.peers[p].dir.path(), after, action);
        self.armed_peer = Some((p, armed));
    }

    /// After a step: a fault that went off ends the process (a crash), or just failed one change.
    async fn settle_io_fault(&mut self) {
        let Some((p, armed)) = self.armed_peer.clone() else {
            return;
        };
        if !sandbox::fault::fired() {
            return;
        }
        sandbox::fault::disarm();
        self.armed_peer = None;
        match armed {
            Armed::Crash => self.kill_restart(p, false).await,
            Armed::Failure => self.trace.push(format!("a disk change of {p} failed")),
            Armed::Outside(token) => {
                self.trace.push(format!("outside write of {token:?} landed at {p}"));
                self.peers[p].watcher.push_back(WatcherEventType::Changed);
            }
        }
    }

    async fn step(&mut self) {
        if self.io_faults && self.armed_peer.is_none() && self.rng.random_range(0..12) == 0 {
            if self.any_point_faults {
                self.arm_fault_at_any_point();
            } else {
                self.arm_io_fault();
            }
        }
        self.step_without_io_faults().await;
        self.settle_io_fault().await;
    }

    async fn step_without_io_faults(&mut self) {
        if self.hostile && self.rng.random_range(0..5) == 0 {
            let (p, e) = (self.rng.random_range(0..self.peers.len()), self.rng.random_range(0..2));
            self.hostile_message(p, e).await;
            self.verify_cache("hostile message");
            self.check_inside();
            return;
        }
        if self.cursors && self.rng.random_range(0..5) == 0 {
            let p = self.rng.random_range(0..self.peers.len());
            self.move_cursor(p);
            return;
        }
        if self.faults && self.rng.random_range(0..20) == 0 {
            self.toggle_fault().await;
            return;
        }
        if self.persist && self.rng.random_range(0..25) == 0 {
            let p = self.rng.random_range(0..self.peers.len());
            let mid_write = self.rng.random_bool(0.5);
            self.kill_restart(p, mid_write).await;
            return;
        }
        let n = self.peers.len();
        let p = self.rng.random_range(0..n);
        let e = self.rng.random_range(0..2);
        match self.rng.random_range(0..18) {
            0 => self.open_editor(p, e).await,
            1..=3 => self.local_edit(p, e),
            4 => self.send_to_daemon(p, e).await,
            5 => {
                self.pull(p, e);
                self.apply_one_inbox(p, e).await;
                self.reconnect_if_disconnected(p, e);
            }
            6 | 7 => {
                let q = self.rng.random_range(0..n);
                if q != p {
                    self.gen_sync(p, q).await;
                }
            }
            8 | 9 => {
                let q = self.rng.random_range(0..n);
                if q != p {
                    self.trace.push(format!("sync msg {p}->{q}"));
                    self.deliver(p, q).await;
                }
            }
            10 if self.disk_writes && !self.creations_only => self.disk_write(p).await,
            11 if self.disk_writes => self.watcher(p).await,
            12 if self.disk_writes && self.tokens.is_none() => self.disk_remove(p),
            13 if self.disk_writes => self.disk_create(p),
            14 if self.disk_writes => self.close_editor(p, e).await,
            15 | 16 if self.replace => {
                let binary = self.rng.random_range(0..4) == 0;
                self.disk_replace(p, binary).await;
            }
            _ => {}
        }
        self.verify_cache(&format!("step {}", self.trace.last().cloned().unwrap_or_default()));
        self.check_inside();
        // The daemons' retry timers.
        if self.io_faults {
            for peer in self.peers.iter_mut().filter(|peer| peer.actor.last_save == LastSave::Failed) {
                peer.actor.handle_message(DocMessage::RescanFiles);
            }
        }
    }

    /// Between actor messages (`disk_edits` is drained), every file an editor connection has
    /// open has the daemon's shared text as its OT server text.
    fn check_inside(&mut self) {
        if self.violation.is_some() {
            return;
        }
        for p in 0..self.peers.len() {
            let actor = &self.peers[p].actor;
            for (id, conn) in &actor.editor_connections {
                let Some(server) = conn.server_text(&self.path) else {
                    continue;
                };
                let shared = actor.current_file_content(&self.path);
                if shared != Some(&Content::String(server.to_string())) {
                    self.violation = Some(format!(
                        "inside_ok: peer {p} editor {id} server {server:?} != shared {shared:?}"
                    ));
                    return;
                }
            }
        }
    }

    async fn quiesce(&mut self) {
        for _ in 0..500 {
            let mut busy = false;
            for p in 0..self.peers.len() {
                if !self.peers[p].watcher.is_empty() {
                    self.watcher(p).await;
                    busy = true;
                }
                for e in 0..2 {
                    self.pull(p, e);
                    if self.peers[p].editors[e]
                        .as_ref()
                        .is_some_and(|c| !c.to_daemon.is_empty())
                    {
                        self.send_to_daemon(p, e).await;
                        busy = true;
                    }
                    self.pull(p, e);
                    while self.peers[p].editors[e]
                        .as_ref()
                        .is_some_and(|c| !c.inbox.is_empty())
                    {
                        self.apply_one_inbox(p, e).await;
                        busy = true;
                    }
                    busy |= self.reconnect_if_disconnected(p, e);
                    self.check_inside();
                }
                if let Some(duplicate) = self.duplicated_token() {
                    self.violation.get_or_insert(duplicate);
                    return;
                }
            }
            let before: Vec<_> = (0..self.peers.len())
                .map(|p| self.peers[p].actor.current_file_content(&self.path).cloned())
                .collect();
            self.sync_all().await;
            if self.unsettled {
                return;
            }
            if let Some(duplicate) = self.duplicated_token() {
                self.violation.get_or_insert(duplicate);
                return;
            }
            let after: Vec<_> = (0..self.peers.len())
                .map(|p| self.peers[p].actor.current_file_content(&self.path).cloned())
                .collect();
            if before != after {
                busy = true;
            }
            // Cursors can have filled an outbox since then.
            busy |= self.peers.iter().any(|peer| {
                (0..2).any(|e| peer.editors[e].is_some() && !peer.actor.editor_connections.contains_key(&(e + 1)))
            });
            if !busy {
                return;
            }
        }
        panic!("did not quiesce");
    }

    fn check(&mut self) -> Result<(), String> {
        let n = self.peers.len();
        let reference = self.peers[0].actor.current_file_content(&self.path).cloned();
        for p in 0..n {
            let actor = &mut self.peers[p].actor;
            let cache = actor.current_file_content(&self.path).cloned();
            // The cache must equal what the CRDT really holds.
            let bytes = actor.crdt_doc.save_copy();
            let fresh = Document::load(&bytes);
            let real = fresh.current_file_content(&self.path).cloned();
            if cache != real {
                return Err(format!("peer {p}: cache {cache:?} != crdt {real:?}"));
            }
            if cache != reference {
                return Err(format!("peer {p}: {cache:?} != peer 0 {reference:?}"));
            }
            if cache.is_none()
                && self.peers[p].dir.path().join(&self.name).exists() {
                    return Err(format!("peer {p}: file removed in crdt but on disk"));
                }
            if self.replace
                && let Some(Content::Bytes(bytes)) = &cache
                && self.peers[p].editors.iter().all(Option::is_none)
            {
                let disk = std::fs::read(self.peers[p].dir.path().join("a")).unwrap_or_default();
                if &disk != bytes {
                    return Err(format!("peer {p}: disk {disk:?} != crdt bytes {bytes:?}"));
                }
            }
            if let Some(Content::String(text)) = &cache {
                for e in 0..2 {
                    if let Some(ed) = &self.peers[p].editors[e]
                        && self.peers[p].actor.editor_connections[&(e + 1)].owns(&self.path)
                        && &ed.buffer != text
                    {
                        let ot = self.peers[p].actor.editor_connections[&(e + 1)].debug_ot(&self.path);
                        return Err(format!("peer {p} editor {e}: editor {:?} != crdt {text:?}; rev_daemon {} rev_editor {} ot {ot}", ed.buffer, ed.rev_daemon, ed.rev_editor));
                    }
                }
                // The daemon only keeps the disk of files no editor owns in step.
                if !self.replace && self.peers[p].editors.iter().any(Option::is_some) {
                    continue;
                }
                // A file the user deleted under an open editor stays deleted while its text is empty.
                let disk = std::fs::read_to_string(self.peers[p].dir.path().join(&self.name))
                    .or_else(|e| if text.is_empty() { Ok(String::new()) } else { Err(e) })
                    .map_err(|e| format!("peer {p}: disk: {e}"))?;
                if &disk != text {
                    return Err(format!("peer {p}: disk {disk:?} != crdt {text:?}"));
                }
            }
        }
        Ok(())
    }
}

impl World {
    /// The shared text of the file and of its conflict copies (`<name>.conflict-*`) at peer `p`,
    /// as one text: where the texts of concurrently created files end up.
    fn text_with_conflict_copies(&mut self, p: usize) -> Option<String> {
        let name = self.name.clone();
        let actor = &mut self.peers[p].actor;
        let mut text = match actor.current_file_content(&self.path) {
            Some(Content::String(text)) => Some(text.clone()),
            _ => None,
        };
        let mut copies: Vec<RelativePath> = actor
            .crdt_doc
            .files()
            .into_iter()
            .filter(|file| file.display().to_string().starts_with(&format!("{name}.conflict-")))
            .collect();
        copies.sort_by_key(|copy| copy.display().to_string());
        for copy in copies {
            if let Some(Content::String(copied)) = actor.current_file_content(&copy) {
                text.get_or_insert_with(String::new).push_str(copied);
            }
        }
        text
    }

    /// A character that a daemon's text or file holds twice: an edit applied twice.
    fn duplicated_token(&mut self) -> Option<String> {
        self.tokens.as_ref()?;
        for p in 0..self.peers.len() {
            let on_disk = std::fs::read_to_string(self.peers[p].dir.path().join(&self.name)).ok();
            let shared = self.text_with_conflict_copies(p);
            let tokens = self.tokens.as_ref()?;
            for (place, text) in [("shared text", shared), ("file", on_disk)] {
                let Some(text) = text else { continue };
                if let Some(token) = tokens
                    .inserted
                    .iter()
                    .find(|token| text.chars().filter(|c| c == *token).count() > 1)
                {
                    return Some(format!("peer {p}: {place} {text:?} holds {token:?} twice"));
                }
            }
        }
        None
    }

    /// With insert-only editing, the final text of every peer holds every inserted character
    /// exactly once: no edit lost, none applied twice. Characters typed in an editor and not
    /// sent when its daemon was killed may be missing.
    fn check_tokens(&mut self) -> Result<(), String> {
        if self.tokens.is_none() {
            return Ok(());
        }
        for p in 0..self.peers.len() {
            let text = match self.text_with_conflict_copies(p) {
                Some(text) => text,
                None if self.tokens.as_ref().is_some_and(|t| t.inserted.is_empty()) => continue,
                None => return Err(format!("peer {p}: no text")),
            };
            let tokens = self.tokens.as_ref().expect("checked above");
            for token in &tokens.inserted {
                let n = text.chars().filter(|c| c == token).count();
                let lost_ok = tokens.lost_with_the_editor.contains(token);
                if n > 1 || (n == 0 && !lost_ok) {
                    return Err(format!(
                        "peer {p}: edit {token:?} (U+{:04X}) appears {n} times in {text:?}",
                        *token as u32
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Insert-only seeds with the lost-edit check. `persist` adds killed and restarted daemons;
/// without `initial_file`, peers create the file concurrently.
async fn run_token_seed(
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
) -> Result<(), String> {
    run_token_seed_with(seed, peers, steps, persist, initial_file, false).await
}

async fn run_token_seed_with(
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
    faults: bool,
) -> Result<(), String> {
    run_token_seed_full(seed, peers, steps, persist, initial_file, faults, false).await
}

async fn run_any_point_seed(seed: u64) -> Result<(), String> {
    let initial_file = !seed.to_string().starts_with("29");
    run_token_world(seed, 3, 100, true, initial_file, true, true, true).await
}

#[expect(clippy::fn_params_excessive_bools)]
async fn run_token_seed_full(
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
    faults: bool,
    io_faults: bool,
) -> Result<(), String> {
    run_token_world(seed, peers, steps, persist, initial_file, faults, io_faults, false).await
}

#[expect(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
async fn run_token_world(
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
    faults: bool,
    io_faults: bool,
    any_point_faults: bool,
) -> Result<(), String> {
    let mut w = World::with(seed, peers, "a", initial_file, persist).await;
    w.io_faults = io_faults;
    w.any_point_faults = any_point_faults;
    w.disk_writes = true;
    w.creations_only = std::env::var_os("RACE_CREATIONS_ONLY").is_some();
    w.faults = faults;
    w.verbose = true;
    w.tokens = Some(Tokens::default());
    for _ in 0..steps {
        w.step().await;
        if let Some(duplicate) = w.duplicated_token() {
            w.violation.get_or_insert(duplicate);
            break;
        }
    }
    w.end_faults().await;
    w.quiesce().await;
    let fail = |w: &mut World, e: String| {
        let peers: Vec<String> = (0..w.peers.len())
            .map(|p| {
                let actor = &mut w.peers[p].actor;
                let heads: Vec<String> = actor
                    .crdt_doc
                    .get_heads()
                    .iter()
                    .map(|h| h.to_string()[..6].to_owned())
                    .collect();
                format!("peer {p}: {:?} heads {heads:?}", actor.current_file_content(&w.path))
            })
            .collect();
        format!("seed {seed}: {e}\n{}\ntrace:\n{}", peers.join("\n"), w.trace.join("\n"))
    };
    if let Some(v) = &w.violation {
        let v = v.clone();
        return Err(fail(&mut w, v));
    }
    if w.unsettled {
        return Err(fail(&mut w, "sync did not settle".into()));
    }
    if let Err(e) = w.check() {
        return Err(fail(&mut w, e));
    }
    if let Err(e) = w.check_tokens() {
        return Err(fail(&mut w, e));
    }
    Ok(())
}

#[tokio::test]
async fn no_edit_is_lost_or_applied_twice_two_peers() {
    for seed in 0..seed_count(60) {
        if let Err(e) = run_token_seed(20_000 + seed, 2, 60, false, true).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn no_edit_is_lost_or_applied_twice_three_peers() {
    for seed in 0..seed_count(40) {
        if let Err(e) = run_token_seed(21_000 + seed, 3, 80, false, true).await {
            panic!("{e}");
        }
    }
}

/// Editors read rarely and are disconnected after a few unread batches, while saving fails now and
/// then, daemons are killed and Git runs: an editor that reconnects from the last text it knows the
/// daemon had neither loses nor repeats an edit, and an answered edit is always saved.
#[tokio::test]
async fn no_edit_is_lost_or_applied_twice_when_editors_do_not_read() {
    let mut n_disconnected = 0;
    let first = std::env::var("RACE_FIRST").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    for seed in first..first + seed_count(120) {
        let mut w = World::with(28_000 + seed, 2, "a", true, true).await;
        w.tokens = Some(Tokens::default());
        w.disk_writes = true;
        w.faults = true;
        w.cursors = true;
        w.max_waiting_bytes = Some(600);
        for _ in 0..150 {
            w.step().await;
        }
        w.end_faults().await;
        w.quiesce().await;
        n_disconnected += w.trace.iter().filter(|line| line.starts_with("daemon ")).count();
        let result = match (w.violation.clone(), w.unsettled) {
            (Some(violation), _) => Err(violation),
            (None, true) => Err("sync did not settle".into()),
            (None, false) => w.check().and_then(|()| w.check_tokens()),
        };
        assert!(result.is_ok(), "seed {seed}: {result:?}\n{}", w.trace.join("\n"));
    }
    assert!(n_disconnected > 20, "only {n_disconnected} disconnected");
}

/// While saving fails, no other editor and no peer gets the unsaved text, not even one that
/// connects then. After a kill in that state every copy agrees and holds the text once.
#[tokio::test]
async fn unsaved_text_goes_nowhere_and_survives_a_kill_once() {
    for start_over in [false, true] {
        let mut w = World::with(1, 2, "a", true, true).await;
        w.tokens = Some(Tokens::default());
        w.open_editor(0, 0).await;
        w.open_editor(0, 1).await;
        w.open_editor(1, 0).await;
        w.quiesce().await;
        w.peers[0].actor.persist_successes_left = Some(0);
        w.local_edit(0, 0);
        let token = w.tokens.as_ref().expect("tokens").inserted[0];
        w.send_to_daemon(0, 0).await;
        w.move_cursor(0);
        if start_over {
            w.peers[0].editors[1] = None;
            w.peers[0].actor.handle_message(DocMessage::CloseEditorConnection(2));
            w.peers[0].actor.handle_message(DocMessage::NewEditorConnection(2));
        }
        w.sync_all().await;
        for (p, e) in [(0, 0), (0, 1), (1, 0)] {
            w.pull(p, e);
            if let Some(editor) = &w.peers[p].editors[e] {
                assert!(editor.inbox.is_empty(), "editor {p}.{e} got {:?}", editor.inbox);
            }
        }
        assert!(all_texts(&w.peers[0].actor.crdt_doc).contains(token));
        assert!(!all_texts(&w.peers[1].actor.crdt_doc).contains(token));
        assert!(!w.peers[1].actor.ephemeral_states.contains_key("0"), "the cursor came");
        w.kill_restart(0, false).await;
        assert!(!all_texts(&w.peers[0].actor.crdt_doc).contains(token));
        w.quiesce().await;
        assert_eq!(w.violation, None);
        w.check().and_then(|()| w.check_tokens()).unwrap();
        assert!(all_texts(&w.peers[1].actor.crdt_doc).contains(token));
    }
}

/// No daemon gets a cursor before the text it stands in, also while saving fails and while a
/// change needs several messages, and in the end each has the newest cursor of every other.
#[tokio::test]
async fn a_cursor_never_overtakes_its_text_and_the_newest_one_arrives() {
    for seed in 0..seed_count(50) {
        let mut w = World::with(29_000 + seed, 3, "a", true, true).await;
        w.persist = false; // No daemon is killed: that loses its cursors.
        w.disk_writes = true;
        w.faults = true;
        w.cursors = true;
        for _ in 0..150 {
            w.step().await;
        }
        w.end_faults().await;
        for p in 0..3 {
            w.move_cursor(p);
        }
        w.quiesce().await;
        assert!(w.violation.is_none(), "seed {seed}: {:?}\n{}", w.violation, w.trace.join("\n"));
        for (p, peer) in w.peers.iter().enumerate() {
            let newest: Vec<usize> = (0..3)
                .map(|q| peer.actor.ephemeral_states[&q.to_string()].sequence_number)
                .collect();
            let expected: Vec<usize> = (1..=3).map(|n| w.n_cursor_moves - 3 + n).collect();
            assert_eq!(newest, expected, "seed {seed}: at peer {p}");
        }
    }
}

#[tokio::test]
async fn no_edit_is_lost_when_peers_create_the_file_concurrently() {
    let first = std::env::var("RACE_FIRST").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    for seed in first..first + seed_count(60) {
        if let Err(e) = run_token_seed(22_000 + seed, 3, 60, false, false).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn no_edit_is_lost_with_git_commands_and_failing_saves() {
    for seed in 0..seed_count(60) {
        if let Err(e) = run_token_seed_with(24_000 + seed, 3, 120, true, true, true).await {
            panic!("{e}");
        }
    }
}

/// Editors that send arbitrary messages between ordinary editing: no daemon crashes, writes
/// outside its directory, or breaks its invariants, and all copies still agree afterwards.
#[tokio::test]
async fn hostile_editor_messages_do_not_crash_or_corrupt_the_daemon() {
    for seed in 0..seed_count(80) {
        let mut w = World::with(25_000 + seed, 2, "a", true, true).await;
        w.disk_writes = true;
        w.hostile = true;
        for _ in 0..80 {
            w.step().await;
        }
        w.end_faults().await;
        w.quiesce().await;
        let outside = w.peers[0].dir.path().parent().unwrap().join("escape-hostile-sim");
        assert!(!outside.exists(), "seed {seed}: a path outside the directory was written");
        let fail = |w: &World, e: String| format!("seed {seed}: {e}\ntrace:\n{}", w.trace.join("\n"));
        if let Some(v) = &w.violation {
            panic!("{}", fail(&w, v.clone()));
        }
        let reference = w.peers[0].actor.current_file_content(&w.path).cloned();
        for p in 0..w.peers.len() {
            let cache = w.peers[p].actor.current_file_content(&w.path).cloned();
            let real = Document::load(&w.peers[p].actor.crdt_doc.save_copy())
                .current_file_content(&w.path)
                .cloned();
            assert!(cache == real, "{}", fail(&w, format!("peer {p}: cache {cache:?} != crdt {real:?}")));
            assert!(cache == reference, "{}", fail(&w, format!("peer {p}: {cache:?} != peer 0 {reference:?}")));
        }
    }
}

/// Peers create the file concurrently while daemons are killed and restarted: the text that a
/// peer's file displaces is saved in a file of its own, in the same change that displaces it.
#[tokio::test]
async fn no_edit_is_lost_when_peers_create_the_file_and_daemons_restart() {
    for seed in 0..seed_count(60) {
        if let Err(e) = run_token_seed(26_000 + seed, 3, 90, true, false).await {
            panic!("{e}");
        }
    }
}

/// A change of the disk fails, or the daemon dies, at a random one of its changes of the disk
/// (the document's save, a file's replacement, the pending record, ...): nothing sent to a peer,
/// no edit of an editor that reached the daemon, is lost or applied twice.
#[tokio::test]
async fn no_edit_is_lost_at_any_failing_or_crashing_disk_change() {
    for seed in 0..seed_count(80) {
        if let Err(e) = run_token_seed_full(27_000 + seed, 3, 100, true, true, true, true).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn no_edit_is_lost_when_daemons_are_killed_and_restarted() {
    for seed in 0..seed_count(60) {
        if let Err(e) = run_token_seed(23_000 + seed, 3, 90, true, true).await {
            panic!("{e}");
        }
    }
}

// Seeds that failed before the fixes: 23033 (a change merged from a file was sent to a peer
// before it was saved; the crash lost it here, the restart merged the same text again, and both
// copies survived) and 23102 (a crash with an editor open dropped the record of a peer's change
// the file did not have yet, and the restart deleted that change for everyone).
#[tokio::test]
async fn crash_regression_seeds() {
    for seed in [23_033, 23_102] {
        if let Err(e) = run_token_seed(seed, 3, 90, true, true).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn fault_regression_seeds() {
    for seed in [25_218] {
        if let Err(e) = run_token_seed_with(seed, 3, 120, true, true, true).await {
            panic!("{e}");
        }
    }
}

async fn run_seed(seed: u64, peers: usize, steps: usize, disk_writes: bool) -> Result<(), String> {
    run_seed_with(seed, peers, steps, disk_writes, false).await
}

async fn run_seed_with(seed: u64, peers: usize, steps: usize, disk_writes: bool, replace: bool) -> Result<(), String> {
    let mut w = World::new(seed, peers).await;
    w.disk_writes = disk_writes;
    w.replace = replace;
    for _ in 0..steps {
        w.step().await;
        if std::env::var("RACE_STEPCHECK").is_ok() {
            for p in 0..peers {
                let actor = &mut w.peers[p].actor;
                let cache = actor.current_file_content(&w.path).cloned();
                let real = Document::load(&actor.crdt_doc.save_copy()).current_file_content(&w.path).cloned();
                if cache != real {
                    return Err(format!("step check: peer {p} cache {cache:?} crdt {real:?}\ntrace:\n{}", w.trace.join("\n")));
                }
            }
        }
    }
    w.quiesce().await;
    if let Some(v) = &w.violation {
        return Err(format!("seed {seed}: {v}\ntrace:\n{}", w.trace.join("\n")));
    }
    if w.unsettled {
        w.unsettled = false;
        w.verbose = true;
        for round in 0..6 {
            w.sync_all_rounds(1).await;
            for p in 0..peers {
                let c = w.peers[p].actor.current_file_content(&w.path).cloned();
                let d = std::fs::read_to_string(w.peers[p].dir.path().join(&w.name)).ok();
                let heads = w.peers[p].actor.crdt_doc.get_heads();
                let files = w.peers[p].actor.crdt_doc.files();
                w.trace.push(format!("round {round} peer {p}: crdt {c:?} disk {d:?} editor {} heads {heads:?} files {files:?}", w.peers[p].editors.iter().any(Option::is_some)));
            }
        }
        return Err(format!("seed {seed}: sync did not settle\ntrace:\n{}", w.trace.join("\n")));
    }
    w.check().map_err(|e| format!("seed {seed}: {e}\ntrace:\n{}", w.trace.join("\n")))
}

#[tokio::test]
async fn random_interleavings_converge_two_peers() {
    for seed in 0..seed_count(60) {
        if let Err(e) = run_seed(seed, 2, 60, true).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn random_interleavings_converge_three_peers() {
    for seed in 0..seed_count(40) {
        if let Err(e) = run_seed(1000 + seed, 3, 80, true).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn random_replacements_converge_two_peers() {
    for seed in 0..seed_count(50) {
        if let Err(e) = run_seed_with(5000 + seed, 2, 70, true, true).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn random_replacements_converge_three_peers() {
    for seed in 0..seed_count(100) {
        if let Err(e) = run_seed_with(8000 + seed, 3, 90, true, true).await {
            panic!("{e}");
        }
    }
}

// Seeds that failed before the fixes: 8067 (a text object that lost a concurrent replacement
// becomes visible when the winner is deleted, with none of its text reported as patches, so
// the cache stayed empty) and 8189 (a deletion under an open editor lost against a peer's
// text and the surviving text was never written back to disk), 8789 (concurrent binary
// replacements: the cache took the losing value).
#[tokio::test]
async fn replacement_regression_seeds() {
    for seed in [8067, 8189, 8789] {
        if let Err(e) = run_seed_with(seed, 3, 90, true, true).await {
            panic!("{e}");
        }
    }
}

fn seed_count(default: u64) -> u64 {
    std::env::var("RACE_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

#[tokio::test]
#[tracing_test::traced_test]
async fn single_seed_debug() {
    let Some(seed) = std::env::var("RACE_SEED").ok().and_then(|s| s.parse().ok()) else {
        return;
    };
    let peers = std::env::var("RACE_PEERS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    let steps = std::env::var("RACE_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(80);
    if let Err(e) = run_seed(seed, peers, steps, true).await {
        panic!("{e}");
    }
}

// A peer removes its disk file because another peer deleted the file. When the file is created
// again later, the peer must write it instead of mistaking the stale disk record for a local
// deletion and deleting the new file from the shared document for everyone.
#[tokio::test]
async fn recreated_file_is_not_deleted_by_peer_that_removed_it() {
    let mut w = World::new(0, 2).await;
    let (a, b) = (w.peers[0].dir.path().join("a"), w.peers[1].dir.path().join("a"));
    assert_eq!(std::fs::read_to_string(&b).unwrap(), "one\ntwo\nthree\n");
    std::fs::remove_file(&a).unwrap();
    w.peers[0].watcher.push_back(WatcherEventType::Removed);
    w.watcher(0).await;
    w.sync_all().await;
    assert!(!b.exists(), "deletion reaches the other peer");
    std::fs::write(&a, "new\n").unwrap();
    w.peers[0].watcher.push_back(WatcherEventType::Created);
    w.watcher(0).await;
    w.sync_all().await;
    w.check().unwrap();
    assert_eq!(std::fs::read_to_string(&b).unwrap(), "new\n");
    assert_eq!(std::fs::read_to_string(&a).unwrap(), "new\n");
}

// An outside process can write the very text a peer's edit has just made shared, between the
// daemon's disk read and its comparison. The daemon then finds the bytes equal and does not write,
// but must still record them as the last bytes seen: with the old record, the watcher event for
// that write merged the text as a concurrent outside edit and duplicated it.
#[test]
fn found_equal_bytes_are_recorded_as_last_seen_on_disk() {
    let dir = tempdir().unwrap();
    std::fs::write(dir.path().join("a"), "ab").unwrap();
    let mut actor = peer_actor(&dir, true);
    let path = RelativePath::new("a");
    actor.disk_content.insert(path.clone(), b"a".to_vec());
    actor.crdt_doc.update_text("ab", &path);
    actor.ensure_file_has_bytes(&path, b"ab").unwrap();
    assert_eq!(actor.disk_content.get(&path), Some(&b"ab".to_vec()));
    actor.file_created_or_changed(&path);
    assert_eq!(
        actor.current_file_content(&path),
        Some(&Content::String("ab".into()))
    );
}

// The plugin protocol has no session id: an editor applies a daemon edit iff its revision equals
// the editor's own edit count. After close and reopen on one connection the count restarts at 0,
// so a daemon edit of the old session that is still in flight is applied to the new buffer.
// Editors must therefore take the daemon's answer to `close` (which follows every earlier daemon
// edit on the connection) before opening again, as the VS Code plugin does; the Emacs plugin
// ignores edits until its `open` is answered. Verus model: daemon_proof (`reopen_without_barrier`).
#[test]
fn reopened_session_applies_stale_daemon_edit_unless_old_messages_are_drained() {
    let mut old_server = crate::ot::OTServer::new("a".into());
    let mut delta = TextDelta::default();
    delta.insert("x");
    delta.retain(1);
    let stale = old_server.apply_crdt_change(&delta).unwrap();
    assert_eq!(stale.revision, 0);
    // The daemon writes "xa" to disk, the editor reopens it: a fresh session at revision 0.
    let new_server = crate::ot::OTServer::new("xa".into());
    let mut buffer = "xa".to_string();
    // Without a barrier the stale message (revision 0 == the new editor revision 0) is accepted.
    let accepted = stale.revision == 0;
    assert!(accepted);
    buffer = apply_editor_delta(&buffer, &stale.delta);
    assert_ne!(buffer, new_server.current_content(), "editor diverged: {buffer:?}");
    // With the barrier the stale message is read before the new session exists and dropped.
    assert_eq!(new_server.current_content(), "xa");
}

// Property behind the disk-coherence proof (daemon_proof/daemon_proof/disk_full.rs, `axiom_merge_clean`):
// when the shared text still equals the last bytes seen on disk, an outside change is merged to
// exactly the outside text, so shared text and disk agree again without a write.
#[test]
fn merging_an_outside_change_into_unchanged_shared_text_gives_the_outside_text() {
    let mut rng = StdRng::seed_from_u64(7);
    let alphabet = ["x", "y", "z", "\n", "é", "🥕", " "];
    let random = |rng: &mut StdRng| -> String {
        let n = rng.random_range(0..12);
        repeat_with(|| alphabet[rng.random_range(0..alphabet.len())])
            .take(n)
            .collect()
    };
    let dir = tempdir().unwrap();
    let mut actor = peer_actor(&dir, true);
    let path = RelativePath::new("m");
    for _ in 0..400 {
        let (base, outside) = (random(&mut rng), random(&mut rng));
        actor.crdt_doc.update_text(&base, &path);
        actor.disk_content.insert(path.clone(), base.clone().into_bytes());
        actor.merge_disk_content(&path, outside.clone().into_bytes());
        assert_eq!(
            actor.current_file_content(&path),
            Some(&Content::String(outside.clone())),
            "base {base:?} outside {outside:?}"
        );
    }
}

// File names with URI-reserved characters: the editor's `open` and `edit` must land in that very
// file, the shared document must key it by that name, and the other peer must write that file.
#[tokio::test]
async fn reserved_character_file_names_survive_editor_to_daemon_to_peer() {
    for name in ["a#b?c%20d e", "x?y", "100%", "back\\slash", "caf\u{e9} #1", "%2e%2e", "q#"] {
        let mut w = World::named(0, 2, name).await;
        let (a, b) = (w.peers[0].dir.path().join(name), w.peers[1].dir.path().join(name));
        assert_eq!(std::fs::read_to_string(&b).unwrap(), "one\ntwo\nthree\n", "{name}");
        w.open_editor(0, 0).await;
        w.local_edit(0, 0);
        w.send_to_daemon(0, 0).await;
        w.sync_all().await;
        let expected = w.peers[0].editors[0].as_ref().unwrap().buffer.clone();
        w.check().unwrap();
        assert_eq!(std::fs::read_to_string(&b).unwrap(), expected, "{name}");
        assert_eq!(std::fs::read_to_string(&a).unwrap(), expected, "{name}");
        for p in &w.peers {
            let listed: Vec<_> = std::fs::read_dir(p.dir.path())
                .unwrap()
                .filter_map(Result::ok)
                .filter(|e| e.file_name() != ".teamtypev")
                .collect();
            assert_eq!(listed.len(), 1, "{name}: stray files {listed:?}");
        }
    }
}

// An outside process creates a file that the daemon has never seen (no `disk_content` record)
// while a peer creates the same path. If the daemon writes the peer's text before the watcher
// event for the outside file arrives, the displaced outside bytes must still reach the shared
// document; the later watcher event only sees the daemon's own bytes.
#[test]
fn outside_created_file_displaced_before_its_watcher_event_is_merged() {
    for persist in [false, true] {
        let dir = tempdir().unwrap();
        let mut actor = peer_actor(&dir, true);
        actor.persist = persist;
        let path = RelativePath::new("n");
        actor.crdt_doc.update_text("peer\n", &path);
        std::fs::write(dir.path().join("n"), "local\n").unwrap();
        assert!(!actor.disk_content.contains_key(&path));
        actor.write_file(&path);
        actor.file_created_or_changed(&path);
        let shared = match actor.current_file_content(&path) {
            Some(Content::String(text)) => text.clone(),
            other => panic!("unexpected {other:?}"),
        };
        assert!(shared.contains("local"), "outside text lost: {shared:?}");
        assert!(shared.contains("peer"), "shared text replaced by the outside file: {shared:?}");
        assert_eq!(std::fs::read_to_string(dir.path().join("n")).unwrap(), shared);
    }
}

// A peer deletes a file while an outside process on this peer has rewritten it and the watcher
// event for that write is not yet handled. Applying the peer's delete removes the disk file
// without comparing it to `disk_content`, so the outside text is gone from disk and from every
// document; the late watcher event finds no file. (On restart the same race is resolved the other
// way: "Changed on disk while peers deleted it: the edit wins and is shared again.")
// Failed before the fix on branch tvd-review.
#[tokio::test]
async fn peer_delete_keeps_an_unhandled_outside_write() {
    let mut w = World::new(1, 2).await;
    let file1 = w.peers[1].dir.path().join("a");
    assert_eq!(std::fs::read_to_string(&file1).unwrap(), "one\ntwo\nthree\n");
    // Peer 0 deletes the file.
    std::fs::remove_file(w.peers[0].dir.path().join("a")).unwrap();
    let path = w.path.clone();
    w.peers[0].actor.file_created_or_changed(&path);
    // Peer 1: an outside write whose watcher event is still queued.
    std::fs::write(&file1, "one\ntwo\nthree\nunsaved work\n").unwrap();
    w.sync_all().await;
    w.peers[1].actor.file_created_or_changed(&path);
    w.sync_all().await;
    let on_disk = std::fs::read_to_string(&file1).ok();
    let shared = w.peers[1].actor.current_file_content(&path).cloned();
    assert!(
        on_disk.as_deref().is_some_and(|t| t.contains("unsaved work"))
            || matches!(&shared, Some(Content::String(t)) if t.contains("unsaved work")),
        "outside write lost: disk {on_disk:?}, shared {shared:?}"
    );
}

// Same race while a Git command runs: the peer's delete is deferred, and an outside write to the
// file during the command is not yet read. `finish_git` applied deferred removals before its
// rescan and without comparing to `disk_content`, so the outside text was lost.
// Failed before the fix on branch tvd-git-removal.
#[tokio::test]
async fn deferred_git_removal_keeps_an_outside_write() {
    let mut w = World::new(1, 2).await;
    let file1 = w.peers[1].dir.path().join("a");
    assert_eq!(std::fs::read_to_string(&file1).unwrap(), "one\ntwo\nthree\n");
    w.peers[1].actor.git_running = true;
    std::fs::remove_file(w.peers[0].dir.path().join("a")).unwrap();
    let path = w.path.clone();
    w.peers[0].actor.file_created_or_changed(&path);
    w.sync_all().await;
    assert!(file1.exists(), "removal must be deferred while Git runs");
    // Outside write (e.g. by the Git command) while Git runs.
    std::fs::write(&file1, "one\ntwo\nthree\nunsaved work\n").unwrap();
    w.peers[1].actor.finish_git().unwrap();
    w.peers[1].actor.file_created_or_changed(&path);
    w.sync_all().await;
    let on_disk = std::fs::read_to_string(&file1).ok();
    let shared = w.peers[1].actor.current_file_content(&path).cloned();
    assert!(
        on_disk.as_deref().is_some_and(|t| t.contains("unsaved work"))
            || matches!(&shared, Some(Content::String(t)) if t.contains("unsaved work")),
        "outside write lost: disk {on_disk:?}, shared {shared:?}"
    );
}


/// At any point of a daemon's disk access (before every look at the disk, before every change of
/// it and between the system calls of one change; also while a killed daemon starts again),
/// the access fails, or the daemon dies, or another program writes the file: no edit is lost or
/// applied twice.
#[tokio::test]
async fn no_edit_is_lost_at_any_point_of_disk_access() {
    sweep_any_point_seeds(28_000, 60).await;
}

/// The same, with peers that create the file concurrently.
#[tokio::test]
async fn no_edit_is_lost_at_any_point_of_disk_access_when_peers_create_the_file() {
    sweep_any_point_seeds(29_000, 40).await;
}

/// Runs seeds from `first` on (after a thousand, from `first` times a thousand on) and reports
/// all that fail. Seeds whose number starts with 29 start without the file.
async fn sweep_any_point_seeds(first: u64, default_count: u64) {
    let mut failures = vec![];
    for n in 0..seed_count(default_count) {
        let seed = if n < 1000 { first + n } else { first * 1000 + n };
        if let Err(e) = run_any_point_seed(seed).await {
            failures.push(e);
        }
    }
    if let Some(first) = failures.first() {
        let heads: Vec<&str> = failures.iter().filter_map(|e| e.lines().next()).collect();
        panic!("{} seeds failed:\n{}\n\n{first}", failures.len(), heads.join("\n"));
    }
}

/// Seed 28365: clearing the pending record of a finished write failed, and the record stayed on
/// disk. A later change of the file and a kill before its write made the restart merge the file
/// from that record's base, older than what the document had merged: a character twice.
/// Seed 28892: the daemon died while appending a change to its saved document, and the restart
/// loaded only the last full save: the changes appended before the torn one were gone, and the
/// restart wrote the old text over what a user had saved to the file.
/// Seeds 29002 and 29008: an editor opened a file that the document did not have yet while the
/// file changed on disk; the part both had was in the shared text twice. Seed 29026 guards the
/// fix: a crash right after such an open must not make the restart delete the file.
#[tokio::test]
async fn any_point_regression_seeds() {
    for seed in [28_365, 28_892, 29_002, 29_008, 29_026] {
        if let Err(e) = run_any_point_seed(seed).await {
            panic!("{e}");
        }
    }
}

/// Another program creates a file and writes it again; an editor that read the first version
/// opens it before the daemon has seen the file. The shared text is the file's text, once: the
/// part the editor and the file both have is not there twice.
#[tokio::test]
async fn opening_a_file_new_to_the_document_keeps_its_text_once() {
    let mut w = World::with(1, 1, "a", false, false).await;
    let file = w.peers[0].dir.path().join("a");
    std::fs::write(&file, "hello\n").unwrap();
    let rewritten = file.clone();
    // Lands after the editor has read the file, at the daemon's first look at the disk.
    sandbox::fault::arm_at_any_point(
        w.peers[0].dir.path(),
        0,
        sandbox::fault::Action::Outside(Box::new(move || {
            std::fs::write(&rewritten, "hello\nworld\n").unwrap();
        })),
    );
    w.open_editor(0, 0).await;
    assert!(sandbox::fault::disarm());
    assert_eq!(
        w.peers[0].actor.current_file_content(&w.path),
        Some(&Content::String("hello\nworld\n".into()))
    );
    assert_eq!(std::fs::read_to_string(&file).unwrap(), "hello\nworld\n");
}

/// Re-runs one seed of that world: `RACE_SEED=28005 cargo test seed_of_the_any_point_world`.
#[tokio::test]
async fn seed_of_the_any_point_world() {
    let Some(seed) = std::env::var("RACE_SEED").ok().and_then(|s| s.parse().ok()) else {
        return;
    };
    if let Err(e) = run_any_point_seed(seed).await {
        panic!("{e}");
    }
}

/// Re-runs one seed of the disk-fault world: `RACE_SEED=27005 cargo test seed_of_the_disk_fault_world`.
#[tokio::test]
async fn seed_of_the_disk_fault_world() {
    let Some(seed) = std::env::var("RACE_SEED").ok().and_then(|s| s.parse().ok()) else {
        return;
    };
    if let Err(e) = run_token_seed_full(seed, 3, 100, true, true, true, true).await {
        panic!("{e}");
    }
}

/// Seed 23371 of the creation world rewrites a file on disk while a peer replaced the base. With
/// `dissimilar::diff` the rewrite repeated a character of the old text; the exact diff does not.
#[tokio::test]
async fn rewriting_a_file_on_disk_repeats_no_character_of_the_old_text() {
    if let Err(e) = run_token_seed(23_371, 3, 60, false, false).await {
        panic!("{e}");
    }
}

/// A tool empties the shared file on one peer's disk, again and again. Everything typed before
/// stays readable in the history of every peer; the wiping peer's trash holds the text that was
/// lost, and never grows past its bounds.
/// Every third seed from `first` on: 3 tests share the seeds, so that they run at the same time.
async fn emptied_files_seeds(first: u64) {
    for seed in (first..seed_count(3)).step_by(3) {
        let mut kept_in_trash = 0;
        let mut w = World::with(26_000 + seed, 3, "a", true, true).await;
        w.disk_writes = true;
        w.tokens = Some(Tokens::default());
        let mut typed_before: Vec<char> = vec![];
        for round in 0..(trash::MAX_ENTRIES as u32 + 6) {
            for _ in 0..30 {
                w.step().await;
            }
            w.quiesce().await;
            let victim = w.rng.random_range(0..w.peers.len());
            // A long paste on the victim's disk, so there is much to lose.
            let paste: String = repeat_with(|| w.tokens.as_mut().unwrap().fresh())
                .take(45)
                .collect();
            let file = w.peers[victim].dir.path().join(&w.name);
            let mut old = std::fs::read_to_string(&file).unwrap_or_default();
            old.push_str(&paste);
            std::fs::write(&file, old).unwrap();
            w.peers[victim].watcher.push_back(WatcherEventType::Changed);
            w.quiesce().await;
            let Some(Content::String(before)) = w.peers[victim].actor.current_file_content(&w.path)
            else {
                continue;
            };
            let before = before.clone();
            typed_before.extend(before.chars());
            let file = w.peers[victim].dir.path().join(&w.name);
            std::fs::write(&file, "").unwrap();
            w.peers[victim].watcher.push_back(WatcherEventType::Changed);
            w.quiesce().await;
            let trash_dir = w.peers[victim].dir.path().join(".teamtypev/trash");
            let entries: Vec<_> = std::fs::read_dir(&trash_dir)
                .map(|d| d.filter_map(Result::ok).collect())
                .unwrap_or_default();
            assert!(entries.len() <= trash::MAX_ENTRIES, "seed {seed}: {} entries", entries.len());
            if before.chars().count() >= trash::MIN_DELETED_CHARS && round < trash::MAX_ENTRIES as u32 {
                let held = entries
                    .iter()
                    .filter_map(|e| std::fs::read_to_string(e.path()).ok())
                    .any(|text| text == before);
                assert!(held, "seed {seed} round {round}: the trash lacks the emptied text {before:?}");
                kept_in_trash += 1;
            }
        }
        for p in 0..w.peers.len() {
            let path = w.path.clone();
            let versions = w.peers[p].actor.crdt_doc.file_versions(&path);
            let all: String = versions.iter().filter_map(|v| v.text.clone()).collect();
            for token in &typed_before {
                assert!(all.contains(*token), "seed {seed}: peer {p}'s history lacks {token:?}");
            }
            assert!(versions.iter().filter(|v| v.existed).all(|v| v.time.is_some()));
        }
        assert!(kept_in_trash >= 7, "seed {seed}: the world should empty big files; only {kept_in_trash}");
    }
}

#[tokio::test]
async fn emptied_files_stay_in_the_history_and_the_trash_stays_bounded_1_of_3() {
    emptied_files_seeds(0).await;
}

#[tokio::test]
async fn emptied_files_stay_in_the_history_and_the_trash_stays_bounded_2_of_3() {
    emptied_files_seeds(1).await;
}

#[tokio::test]
async fn emptied_files_stay_in_the_history_and_the_trash_stays_bounded_3_of_3() {
    emptied_files_seeds(2).await;
}

/// The files of peer `p`'s directory by name, after checking that its daemon shares exactly them.
fn shared_directory(w: &World, p: usize, context: &str) -> std::collections::BTreeMap<String, Vec<u8>> {
    let on_disk: std::collections::BTreeMap<String, Vec<u8>> = std::fs::read_dir(w.peers[p].dir.path())
        .unwrap()
        .filter_map(Result::ok)
        .filter(|entry| entry.file_name() != ".teamtypev")
        .map(|entry| (entry.file_name().to_string_lossy().into_owned(), std::fs::read(entry.path()).unwrap()))
        .collect();
    let actor = &w.peers[p].actor;
    let shared: std::collections::BTreeMap<String, Vec<u8>> = actor
        .crdt_doc
        .files()
        .into_iter()
        .filter(|path| !path.display().to_string().starts_with(".teamtype"))
        .map(|path| {
            let bytes = match actor.current_file_content(&path) {
                Some(Content::String(text)) => text.clone().into_bytes(),
                Some(Content::Bytes(bytes)) => bytes.clone(),
                None => panic!("{context}: peer {p} lists {path} without content"),
            };
            (path.display().to_string(), bytes)
        })
        .collect();
    assert_eq!(on_disk, shared, "{context}: peer {p}'s directory differs from what its daemon shares");
    on_disk
}

/// Someone joins from a directory that already has files, while the joiner's watcher fires,
/// its directory is rescanned and its daemon is stopped and started again at any moment of the
/// join. The sharer's version of every file wins, without the joiner's text ever being merged
/// into it or put in its place for anyone; each of the joiner's files that differs is kept next
/// to it as one conflict copy; the joiner's other files are shared.
#[tokio::test]
async fn joining_from_a_directory_with_files_keeps_the_shared_files_and_a_copy_of_each_that_differs() {
    const SHARED: &str = "one\ntwo\nthree\n";
    const OWN: &str = "the joiner's own text\n";
    for seed in 0..seed_count(60) {
        for persist in [false, true] {
            let context = format!("seed {seed} persist {persist}");
            let mut w = World::with(31_000 + seed, 1, "a", true, persist).await;
            let sharer = w.peers[0].dir.path().to_path_buf();
            std::fs::write(sharer.join("same"), "equal on both sides\n").unwrap();
            std::fs::write(sharer.join("theirs"), "only the sharer has this\n").unwrap();
            std::fs::write(sharer.join("data"), [0xFF, 0, 1]).unwrap();
            w.peers[0].actor.handle_message(DocMessage::RescanFiles);

            let dir = tempdir().unwrap();
            if persist {
                std::fs::create_dir(dir.path().join(".teamtypev")).unwrap();
            }
            let differs = seed % 4 != 0;
            std::fs::write(dir.path().join("a"), if differs { OWN } else { SHARED }).unwrap();
            std::fs::write(dir.path().join("same"), "equal on both sides\n").unwrap();
            std::fs::write(dir.path().join("mine"), "only the joiner has this\n").unwrap();
            std::fs::write(dir.path().join("data"), [0xFE, 7]).unwrap();
            let mut actor = peer_actor_with(&dir, false, true, persist);
            if !persist {
                actor.crdt_doc.set_actor_from_hex(&format!("{:08x}00000001", seed.wrapping_mul(0x9E37_79B9) & 0xFFFF_FFFF));
            }
            w.peers.push(Peer { dir, actor, editors: [None, None], watcher: VecDeque::new(), git: false });
            w.set_up_connections();

            let mut theirs = "only the sharer has this\n".to_string();
            let mut made_during_the_join = false;
            for _ in 0..w.rng.random_range(0..18) {
                match w.rng.random_range(0..9) {
                    // Both go on working during the join.
                    7 => {
                        theirs.push_str("and more\n");
                        std::fs::write(sharer.join("theirs"), &theirs).unwrap();
                        w.peers[0].actor.handle_message(DocMessage::RescanFiles);
                    }
                    8 => {
                        made_during_the_join = true;
                        std::fs::write(w.peers[1].dir.path().join("new"), "made during the join\n").unwrap();
                        w.peers[1].actor.file_created_or_changed(&RelativePath::new("new"));
                    }
                    0 => w.gen_sync(0, 1).await,
                    1 => w.gen_sync(1, 0).await,
                    2 => w.deliver(0, 1).await,
                    3 => w.deliver(1, 0).await,
                    4 => w.peers[1].actor.handle_message(DocMessage::RescanFiles),
                    5 => {
                        let name = ["a", "same", "mine", "data"][w.rng.random_range(0..4)];
                        w.peers[1].actor.file_created_or_changed(&RelativePath::new(name));
                    }
                    _ if persist => {
                        // Stopped, with or without the document saved since the last change.
                        if w.rng.random_bool(0.5) {
                            w.peers[1].actor.persist().unwrap();
                        }
                        w.peers[1].actor = peer_actor_with(&w.peers[1].dir, false, false, true);
                        w.connect_daemon(1);
                    }
                    _ => {}
                }
            }
            for _ in 0..2 {
                w.sync_all().await;
                for peer in &mut w.peers {
                    peer.actor.handle_message(DocMessage::RescanFiles);
                }
            }
            w.sync_all().await;
            w.check().unwrap_or_else(|error| panic!("{context}: {error}"));

            let files = shared_directory(&w, 0, &context);
            assert_eq!(files, shared_directory(&w, 1, &context), "{context}: the directories differ");
            assert_eq!(files["a"], SHARED.as_bytes(), "{context}");
            assert_eq!(files["same"], b"equal on both sides\n", "{context}");
            assert_eq!(files["theirs"], theirs.as_bytes(), "{context}");
            assert_eq!(
                files.get("new").map(Vec::as_slice),
                made_during_the_join.then_some(b"made during the join\n".as_slice()),
                "{context}"
            );
            assert_eq!(files["mine"], b"only the joiner has this\n", "{context}");
            assert_eq!(files["data"], [0xFF, 0, 1], "{context}");
            let copies: Vec<(&String, &Vec<u8>)> =
                files.iter().filter(|(name, _)| name.contains(".conflict-")).collect();
            let mut expected: Vec<(&str, &[u8])> = vec![];
            if differs {
                expected.push(("a.conflict-", OWN.as_bytes()));
            }
            expected.push(("data.conflict-", &[0xFE, 7]));
            assert_eq!(copies.len(), expected.len(), "{context}: conflict copies {copies:?}");
            for ((name, bytes), (prefix, own)) in copies.iter().zip(&expected) {
                assert!(name.starts_with(prefix), "{context}: {name}");
                assert_eq!(bytes.as_slice(), *own, "{context}: {name}");
            }
            assert_eq!(
                files.len(),
                5 + expected.len() + usize::from(made_during_the_join),
                "{context}: {:?}",
                files.keys()
            );
            // Not even for a moment did the joiner's text become the shared file or part of it.
            for p in 0..2 {
                let path = w.path.clone();
                for version in w.peers[p].actor.crdt_doc.file_versions(&path) {
                    let text = version.text.unwrap_or_default();
                    assert!(!text.contains("joiner"), "{context}: peer {p}'s history of the file has {text:?}");
                }
            }
            // The join is over, also for a daemon started later.
            assert!(!w.peers[1].actor.joining, "{context}: the join did not complete");
            if persist {
                assert!(!w.peers[1].dir.path().join(".teamtypev/joining").exists(), "{context}");
                w.peers[1].actor = peer_actor_with(&w.peers[1].dir, false, false, true);
                assert!(!w.peers[1].actor.joining, "{context}: a restart began the join again");
            }
        }
    }
}

/// A joiner whose saved document became unreadable takes the sharer's files like in a first
/// join: its files are not shared before it has the sharer's, and one that differs is kept as a
/// copy instead of competing with the sharer's file.
#[tokio::test]
async fn joiner_with_an_unreadable_saved_document_joins_again_without_merging() {
    let mut w = World::with(32_000, 2, "a", true, true).await;
    let dir = w.peers[1].dir.path().to_path_buf();
    std::fs::write(dir.join(".teamtypev/doc"), b"not a document").unwrap();
    std::fs::write(dir.join("a"), "edited while the document was broken\n").unwrap();
    w.peers[1].actor = peer_actor_with(&w.peers[1].dir, false, false, true);
    w.connect_daemon(1);
    assert!(w.peers[1].actor.joining);
    for _ in 0..2 {
        for peer in &mut w.peers {
            peer.actor.handle_message(DocMessage::RescanFiles);
        }
        w.sync_all().await;
    }
    w.check().unwrap();
    let files = shared_directory(&w, 0, "sharer");
    assert_eq!(files, shared_directory(&w, 1, "joiner"));
    assert_eq!(files["a"], b"one\ntwo\nthree\n");
    let copies: Vec<_> = files.iter().filter(|(name, _)| name.starts_with("a.conflict-")).collect();
    assert_eq!(copies.len(), 1, "{:?}", files.keys());
    assert_eq!(copies[0].1, b"edited while the document was broken\n");
    assert_eq!(files.len(), 2);
}

include!("git_world_tests.rs");

/// A file that another program made and the daemon has not seen, and a peer's file of the same
/// name arriving. The daemon swaps the peer's text in and keeps the other program's file until
/// the merge of both is saved; it dies at any point of that. Both texts are in the shared text
/// after the restart, whichever point it died at.
#[tokio::test]
async fn a_death_while_swapping_in_a_peers_file_keeps_the_unseen_file() {
    for after in 0..60 {
        let mut w = World::with(7, 2, "a", false, true).await;
        w.tokens = Some(Tokens::default());
        std::fs::write(w.peers[0].dir.path().join("a"), "mine\n").unwrap();
        std::fs::write(w.peers[1].dir.path().join("a"), "yours\n").unwrap();
        w.peers[1].watcher.push_back(WatcherEventType::Created);
        w.watcher(1).await;
        w.gen_sync(1, 0).await;
        sandbox::fault::arm_at_any_point(w.peers[0].dir.path(), after, sandbox::fault::Action::Crash);
        w.deliver(1, 0).await;
        let died = sandbox::fault::disarm();
        w.kill_restart(0, false).await;
        w.end_faults().await;
        w.quiesce().await;
        let text = w.text_with_conflict_copies(0).unwrap_or_default();
        assert!(
            text.contains("mine") && text.contains("yours"),
            "died at point {after} (died: {died}): {text:?}\n{}",
            w.trace.join("\n")
        );
    }
}
