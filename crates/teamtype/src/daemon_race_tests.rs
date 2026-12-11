// SPDX-License-Identifier: AGPL-3.0-or-later

// Randomized interleavings of several peers, each with a daemon actor, a directory and editor
// clients, with in-flight messages in every direction. Editor clients follow the VS Code
// plugin's revision rules. After everything is delivered, all copies of every file must agree.

use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::collections::{BTreeSet, VecDeque};
use std::sync::Arc;

use crate::editor_protocol::JSONRPCId;
use crate::document::Content;
use crate::types::{EditorTextDelta, EditorTextOp, Position, Range};
use crate::trash;
use crate::sandbox::Disk as _;
use crate::sim_disk::SimDisk;

/// Which disk a world's daemons use: the real one (a temporary directory, the cross-check) or
/// the in-memory one (`sim_disk`: deterministic, faster, and the other programs can act between
/// the steps of the daemon's disk access).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DiskKind {
    Real,
    Sim,
}

/// A peer's shared directory as another program sees it: whole files read and written in one
/// step, never a point of the daemon's disk access. Cheap to clone into the closure of a fault.
#[derive(Clone)]
enum Medium {
    Real(PathBuf),
    Sim(SimDisk),
}

impl Medium {
    fn path(&self) -> &Path {
        match self {
            Self::Real(path) => path,
            Self::Sim(sim) => sim.base(),
        }
    }

    fn read(&self, name: &str) -> Option<Vec<u8>> {
        match self {
            Self::Real(path) => std::fs::read(path.join(name)).ok(),
            Self::Sim(sim) => sim.raw_read(name),
        }
    }

    fn read_to_string(&self, name: &str) -> Option<String> {
        String::from_utf8(self.read(name)?).ok()
    }

    fn write(&self, name: &str, bytes: impl AsRef<[u8]>) {
        match self {
            Self::Real(path) => std::fs::write(path.join(name), bytes).expect("the other program writes the file"),
            Self::Sim(sim) => sim.raw_write(name, bytes.as_ref()),
        }
    }

    fn mkdir(&self, name: &str) {
        match self {
            Self::Real(path) => std::fs::create_dir(path.join(name)).expect("the directory is made"),
            Self::Sim(sim) => sim.raw_mkdir(name),
        }
    }

    fn remove(&self, name: &str) -> bool {
        match self {
            Self::Real(path) => std::fs::remove_file(path.join(name)).is_ok(),
            Self::Sim(sim) => sim.raw_remove(name),
        }
    }

    fn exists(&self, name: &str) -> bool {
        match self {
            Self::Real(path) => path.join(name).exists(),
            Self::Sim(sim) => sim.raw_exists(name),
        }
    }

    /// The names in a directory, sorted.
    fn list(&self, dir: &str) -> Vec<String> {
        match self {
            Self::Real(path) => {
                let mut names: Vec<String> = std::fs::read_dir(path.join(dir))
                    .into_iter()
                    .flatten()
                    .filter_map(Result::ok)
                    .map(|entry| entry.file_name().to_string_lossy().into_owned())
                    .collect();
                names.sort();
                names
            }
            Self::Sim(sim) => sim.raw_list(dir),
        }
    }

    fn canonical(&self) -> PathBuf {
        std::fs::canonicalize(self.path()).unwrap_or_else(|_| self.path().to_path_buf())
    }

    /// What a daemon on this directory uses to reach it.
    fn disk(&self) -> Box<dyn sandbox::Disk> {
        match self {
            Self::Real(path) => sandbox::real(path),
            Self::Sim(sim) => Box::new(sandbox::Faulted(sim.clone())),
        }
    }
}

/// A peer's directory; a real one is removed when this is dropped.
struct Dir {
    medium: Medium,
    _temp: Option<TempDir>,
}

impl Dir {
    fn new(kind: DiskKind, world: u64, peer: usize) -> Self {
        match kind {
            DiskKind::Real => {
                let temp = tempdir().unwrap();
                Self {
                    medium: Medium::Real(temp.path().to_path_buf()),
                    _temp: Some(temp),
                }
            }
            DiskKind::Sim => Self {
                // Nothing is there on the real disk: a daemon that reached past its disk would
                // find no file.
                medium: Medium::Sim(SimDisk::new(Path::new(&format!("/teamtypev-sim-disk/{world}/{peer}")))),
                _temp: None,
            },
        }
    }
}

impl std::ops::Deref for Dir {
    type Target = Medium;

    fn deref(&self) -> &Medium {
        &self.medium
    }
}

/// Another program inserts `token` somewhere in the file (or creates the file with it): like a
/// user's editor, it reads the file and writes it back with its change.
fn outside_insert(dir: &Medium, name: &str, token: char, at: usize) {
    let old = dir.read_to_string(name).unwrap_or_default();
    let at = at % (old.chars().count() + 1);
    let new: String = old.chars().take(at).chain([token]).chain(old.chars().skip(at)).collect();
    dir.write(name, new);
}

/// What another program does to the shared file in several steps, with the daemon free to act
/// between any two of them (see `Program`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rewrite {
    /// Reads the file, empties it, then writes the new text in two parts through the handle it
    /// opened for the emptying.
    TruncateThenWrite,
    /// Reads the file, removes it, makes it again (empty), then writes the new text through a
    /// handle.
    UnlinkThenCreate,
    /// Opens the file and keeps it open; later appends its character at the end.
    AppendLater,
}

fn tokens_in(bytes: &[u8]) -> BTreeSet<char> {
    String::from_utf8_lossy(bytes)
        .chars()
        .filter(|c| *c as u32 >= 0x4E00)
        .collect()
}

/// Another program that changes the shared file in steps that the daemon's disk access can fall
/// between, on the in-memory disk. It carries its own account of which characters it may make
/// the daemon lose (`may_be_lost`), because they cannot be kept by any daemon:
///
/// - `destroyed`: its write overwrote characters it never read (they entered the file after its
///   read: a stale overwrite);
/// - `orphaned`: it wrote into a file that no name points to, or one the daemon read already and
///   will not read again (the daemon replaced the file under it);
/// - `owed`: the daemon read the file in an intermediate state (emptied, half written, missing)
///   and merged that as the user's change; the characters the file lacked then come back with the
///   program's final write, unless that write lands in an orphan or never comes.
struct Program {
    disk: SimDisk,
    name: String,
    kind: Rewrite,
    token: char,
    at: usize,
    stage: usize,
    /// The text the program read, and the text it means to leave.
    old: String,
    text: String,
    handle: Option<crate::sim_disk::Outside>,
    owed: BTreeSet<char>,
    /// The characters of `owed` that the program's writes put back.
    restored: BTreeSet<char>,
    deletion_merged: bool,
    may_be_lost: BTreeSet<char>,
    /// What a file watcher would report after each step.
    events: Vec<WatcherEventType>,
    log: Vec<String>,
    done: bool,
}

impl Program {
    fn new(disk: SimDisk, name: &str, kind: Rewrite, token: char, at: usize) -> Self {
        Self {
            disk,
            name: name.to_owned(),
            kind,
            token,
            at,
            stage: 0,
            old: String::new(),
            text: String::new(),
            handle: None,
            owed: BTreeSet::default(),
            restored: BTreeSet::default(),
            deletion_merged: false,
            may_be_lost: BTreeSet::default(),
            events: vec![],
            log: vec![],
            done: false,
        }
    }

    /// Whether the program's write through its handle lands in the file named `name`, and
    /// the characters it may cost: for a file no longer there, those it writes.
    fn write_through_handle(&mut self, bytes: &[u8], append: bool) {
        let Some(handle) = self.handle.as_mut() else {
            return;
        };
        let before = self.disk.outside_state(handle);
        let at_path = before.name.as_deref() == Some(Path::new(&self.name));
        if before.seen {
            // The daemon merged the file as it was: what that lacked is gone from its text.
            let wanted = tokens_in(self.old.as_bytes())
                .into_iter()
                .chain(tokens_in(self.text.as_bytes()))
                .collect::<BTreeSet<_>>();
            self.owed.extend(wanted.difference(&tokens_in(&before.bytes)));
        }
        if append {
            self.disk.outside_append(handle, bytes);
        } else {
            self.disk.outside_write(handle, bytes);
        }
        let after = self.disk.outside_state(handle);
        let (before_tokens, after_tokens) = (tokens_in(&before.bytes), tokens_in(&after.bytes));
        self.may_be_lost.extend(before_tokens.difference(&after_tokens));
        if at_path {
            for token in &after_tokens {
                if self.owed.remove(token) {
                    self.restored.insert(*token);
                }
            }
        } else if before.name.is_none() || before.seen {
            self.may_be_lost.extend(tokens_in(bytes));
        }
        self.log.push(format!(
            "writes {:?} into a file {} ({})",
            String::from_utf8_lossy(bytes),
            if at_path { "at the path".to_owned() } else { format!("named {:?}", before.name) },
            if before.seen { "the daemon read it" } else { "unread by the daemon" }
        ));
        self.events.push(WatcherEventType::Changed);
    }

    /// The next step; whether there are more.
    fn step(&mut self) -> bool {
        if self.done {
            return false;
        }
        let stage = self.stage;
        self.stage += 1;
        match (self.kind, stage) {
            (_, 0) => {
                let Some(old) = self.disk.raw_read(&self.name) else {
                    // Nothing to rewrite: it makes the file.
                    self.disk.raw_write(&self.name, self.token.to_string().as_bytes());
                    self.log.push("creates the file".to_owned());
                    self.events.push(WatcherEventType::Created);
                    self.done = true;
                    return false;
                };
                self.old = String::from_utf8_lossy(&old).into_owned();
                let chars: Vec<char> = self.old.chars().collect();
                let at = self.at % (chars.len() + 1);
                self.text = chars[..at].iter().chain([&self.token]).chain(&chars[at..]).collect();
                match self.kind {
                    Rewrite::TruncateThenWrite => {
                        self.handle = self.disk.open_outside(&self.name, true);
                        self.log.push(format!("read {:?} and emptied the file", self.old));
                        self.events.push(WatcherEventType::Changed);
                    }
                    Rewrite::UnlinkThenCreate => {
                        self.disk.watch_missing(&self.name);
                        self.disk.raw_remove(&self.name);
                        self.log.push(format!("read {:?} and removed the file", self.old));
                        self.events.push(WatcherEventType::Removed);
                    }
                    Rewrite::AppendLater => {
                        self.handle = self.disk.open_outside(&self.name, false);
                        self.log.push(format!("opened the file with {:?} in it", self.old));
                    }
                }
            }
            (Rewrite::TruncateThenWrite, 1) => {
                let text = self.text.clone();
                let half = text.char_indices().nth(text.chars().count() / 2).map_or(text.len(), |(i, _)| i);
                self.write_through_handle(&text.as_bytes()[..half], false);
            }
            (Rewrite::TruncateThenWrite, _) => {
                let text = self.text.clone();
                let half = text.char_indices().nth(text.chars().count() / 2).map_or(text.len(), |(i, _)| i);
                self.write_through_handle(&text.as_bytes()[half..], false);
                self.finish_program();
            }
            (Rewrite::UnlinkThenCreate, 1) => {
                if self.disk.take_missed() {
                    // The daemon found the file gone and merged that: its text is gone, and
                    // with it what peers typed meanwhile.
                    self.deletion_merged = true;
                    self.owed.extend(tokens_in(self.old.as_bytes()));
                    self.may_be_lost.extend(tokens_in(self.text.as_bytes()));
                    self.log.push("the daemon looked for the file and found none".to_owned());
                }
                let before = self.disk.raw_read(&self.name).unwrap_or_default();
                self.may_be_lost.extend(tokens_in(&before));
                self.disk.raw_write(&self.name, b"");
                self.handle = self.disk.open_outside(&self.name, false);
                self.log.push(format!("made the file again (it held {:?})", String::from_utf8_lossy(&before)));
                self.events.push(WatcherEventType::Created);
            }
            (Rewrite::UnlinkThenCreate, _) => {
                let text = self.text.clone();
                self.write_through_handle(text.as_bytes(), false);
                self.finish_program();
            }
            (Rewrite::AppendLater, _) => {
                let token = self.token.to_string();
                self.write_through_handle(token.as_bytes(), true);
                self.finish_program();
            }
        }
        !self.done
    }

    fn finish_program(&mut self) {
        self.done = true;
        let owed = std::mem::take(&mut self.owed);
        self.may_be_lost.extend(owed);
    }

    fn finish(&mut self) {
        while self.step() {}
    }
}

/// The program, locked: one thread only ever has it, the lock keeps the world `Send`.
fn locked(program: &Arc<std::sync::Mutex<Program>>) -> std::sync::MutexGuard<'_, Program> {
    program.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// The fault action that makes a program take its next step at the point, and arm itself again
/// for the one after that, a few points later.
fn program_action(
    program: Arc<std::sync::Mutex<Program>>,
    base: PathBuf,
    mut gaps: Vec<usize>,
) -> sandbox::fault::Action {
    sandbox::fault::Action::Outside(Box::new(move || {
        let more = locked(&program).step();
        if more {
            let gap = gaps.pop().unwrap_or(0);
            let next = program_action(program, base.clone(), gaps);
            sandbox::fault::arm_at_any_point(&base, gap, next);
        }
    }))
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
    reader: tokio::net::UnixStream,
    pending_read: Vec<u8>,
    buffer: String,
    /// Daemon edits applied / edits sent, as in the plugin's `Revision`.
    rev_daemon: usize,
    rev_editor: usize,
    inbox: VecDeque<(usize, EditorTextDelta)>,
    to_daemon: VecDeque<(usize, EditorTextDelta)>,
    next_request: usize,
}

struct Peer {
    dir: Dir,
    actor: DocumentActor,
    editors: [Option<EditorClient>; 2],
    /// Watcher events not yet delivered.
    watcher: VecDeque<WatcherEventType>,
    /// A forwarded Git command is running: the daemon defers writes and rescans.
    git: bool,
}

/// Insert-only editing with one fresh character per edit, so that a lost or duplicated edit is
/// visible in the final text. See `World::check_tokens`.
#[derive(Default)]
struct Tokens {
    next: u32,
    inserted: Vec<char>,
    /// Typed in an editor but not yet sent when its daemon was killed: allowed to be lost.
    lost_with_the_editor: HashSet<char>,
    /// Typed in an editor, whether or not it reached the daemon.
    from_editors: HashSet<char>,
    /// A daemon found the file gone while another program replaced it, and merged that deletion
    /// (`Program`): a file deleted and made again is a new file in the shared document, and what
    /// peers typed into the old one meanwhile goes with it. Any character may be missing.
    deletion_merged: bool,
    /// Per character, the peers where another program's rewrite made the daemon delete it with
    /// the rest of the text it merged from an intermediate state, and then insert it again from
    /// the final text. Peers that each do so insert it anew: after all merged it is there once
    /// per such peer.
    reinserted: HashMap<char, HashSet<usize>>,
    /// The characters there were when a look at the disk failed. A look can fail while an editor
    /// opens a file that the document does not have; the daemon then cannot tell what part of
    /// the file the editor's text has in common with it, takes none, and merges the file in from
    /// nothing later: that part is in the text twice. (Taking the editor's text for the base
    /// would lose the buffer's own text instead; the daemon keeps text rather than lose it.)
    look_failed_with: HashSet<char>,
}

impl Tokens {
    /// How often a character may be in the text of a peer, `peers` peers being there: once, but
    /// once per peer that put it back after merging a rewrite's intermediate state, and, for the
    /// text of a file that a daemon found gone while another program made it again, once more
    /// per place a file can come from: the peers' files and conflict copies, and the text an
    /// editor opened with. The daemon made the file again from nothing, and what is made from
    /// nothing at two places merges by keeping both: where their text is the same, nothing
    /// tells it so.
    fn most_copies(&self, token: char, peers: usize) -> usize {
        let put_back = self.reinserted.get(&token).map_or(1, |peers| peers.len().max(1));
        let put_back = if self.look_failed_with.contains(&token) { put_back.max(2) } else { put_back };
        if self.deletion_merged { put_back.max(peers + 1) } else { put_back }
    }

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
    /// A look at the disk fails (`Tokens::look_failed_with`).
    FailedLook,
    /// Another program writes this character into the file.
    Outside(char),
    /// Another program rewrites the file in steps.
    Program(Arc<std::sync::Mutex<Program>>),
}

#[expect(clippy::struct_excessive_bools)]
struct World {
    kind: DiskKind,
    /// Per peer, the heads of the document at the last comparison of its cache with its CRDT.
    verified_heads: Vec<Option<Vec<ChangeHash>>>,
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
    /// Also another program that changes the file in several steps (`Program`), and failing
    /// looks, at any point. Only on the in-memory disk.
    programs: bool,
    failing_looks: bool,
    /// Files are only created on disk, never rewritten there: a rewrite is merged into a text
    /// from the difference between two texts, which can repeat a character when that text was
    /// replaced by a peer's meanwhile.
    creations_only: bool,
    peers: Vec<Peer>,
    states: Vec<Vec<SyncState>>,
    wire: Vec<Vec<VecDeque<AutomergeSyncMessage>>>,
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

fn peer_actor(dir: &TempDir, is_host: bool) -> DocumentActor {
    peer_actor_with(&Medium::Real(dir.path().to_path_buf()), is_host, true, false)
}

/// A daemon actor over `dir`. With `init`, it starts from the files in `dir`; otherwise, as after a
/// restart, from the document it saved there (`persist`).
fn peer_actor_with(dir: &Medium, is_host: bool, init: bool, persist: bool) -> DocumentActor {
    let (_tx, rx) = mpsc::channel(1);
    let (ping, _r) = broadcast::channel::<()>(1);
    let (eph, _e) = broadcast::channel::<EphemeralMessage>(100);
    DocumentActor::with_disk(
        dir.disk(),
        rx,
        ping,
        eph,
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
        Self::on(DiskKind::Real, seed, peers, name, initial_file, persist).await
    }

    /// Like `with`, on the given kind of disk.
    async fn on(
        kind: DiskKind,
        seed: u64,
        peers: usize,
        name: &str,
        initial_file: bool,
        persist: bool,
    ) -> Self {
        let path = RelativePath::new(name);
        let mut ps = vec![];
        for i in 0..peers {
            let dir = Dir::new(kind, seed, i);
            // Which of several concurrently created objects wins depends on the actor ids: make
            // them follow from the seed, so that a failing seed fails again.
            let actor_id = format!(
                "{:08x}{i:08x}",
                seed.wrapping_mul(0x9E37_79B9).wrapping_add(i as u64 * 0x85EB_CA6B) & 0xFFFF_FFFF
            );
            if persist {
                dir.mkdir(".teamtypev");
                dir.write(".teamtypev/marker-id", format!("{actor_id}\n{}", dir.canonical().display()));
            }
            if i == 0 && initial_file {
                dir.write(name, "one\ntwo\nthree\n");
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
            kind,
            verified_heads: vec![None; peers],
            states: vec![vec![SyncState::new(); peers]; peers],
            wire: vec![vec![VecDeque::new(); peers]; peers],
            peers: ps,
            tokens: None,
            persist,
            faults: false,
            hostile: false,
            armed_peer: None,
            io_faults: false,
            any_point_faults: false,
            programs: false,
            failing_looks: false,
            creations_only: false,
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
            // The in-memory disk runs many more seeds: a document that no change touched since
            // the last comparison cannot have a different cache.
            if self.kind == DiskKind::Sim {
                let heads = actor.crdt_doc.get_heads();
                if self.verified_heads[p].as_ref() == Some(&heads) {
                    continue;
                }
                self.verified_heads[p] = Some(heads);
            }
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

    async fn gen_sync(&mut self, i: usize, j: usize) {
        let (tx, rx) = oneshot::channel();
        let state = std::mem::replace(&mut self.states[i][j], SyncState::new());
        self.peers[i]
            .actor
            .handle_message(DocMessage::GenerateSyncMessage {
                state,
                response_tx: tx,
            })
            .await;
        let (state, msg) = rx.await.unwrap();
        self.states[i][j] = state;
        if let Some(msg) = msg {
            self.wire[i][j].push_back(msg);
        }
    }

    async fn deliver(&mut self, i: usize, j: usize) {
        let Some(message) = self.wire[i][j].pop_front() else {
            return;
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
            })
            .await;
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

    async fn pull(&mut self, p: usize, e: usize) {
        let Some(ed) = self.peers[p].editors[e].as_mut() else {
            return;
        };
        let mut buf = vec![0u8; 65536];
        loop {
            // Let the runtime register readiness before the non-blocking read.
            if tokio::time::timeout(Duration::from_millis(2), ed.reader.readable())
                .await
                .is_err()
            {
                break;
            }
            match ed.reader.try_read(&mut buf) {
                Ok(0) => break,
                Ok(n) => ed.pending_read.extend_from_slice(&buf[..n]),
                Err(_) => break,
            }
        }
        while let Some(pos) = ed.pending_read.iter().position(|b| *b == b'\n') {
            let line: Vec<u8> = ed.pending_read.drain(..=pos).collect();
            if let Ok(EditorProtocolMessageToEditor::Edit {
                revision, delta, ..
            }) = serde_json::from_slice::<EditorProtocolMessageToEditor>(&line)
            {
                ed.inbox.push_back((revision, delta));
            }
        }
    }

    async fn open_editor(&mut self, p: usize, e: usize) {
        if self.peers[p].editors[e].is_some() || !self.peers[p].dir.exists(&self.name) {
            return;
        }
        let path = self.path.clone();
        let actor = &mut self.peers[p].actor;
        let uri = plugin_uri(&actor.absolute_path_for_file_path(&path));
        let (stream, reader) = tokio::net::UnixStream::pair().unwrap();
        let (_, writer) = tokio::io::split(stream);
        actor.editor_connections.insert(
            e + 1,
            (
                EditorConnection::new("t".into(), actor.app_config.clone()),
                tokio_util::codec::FramedWrite::new(writer, editor::OutgoingProtocolCodec),
            ),
        );
        // The editor reads the file, then opens it. As in the plugin, it opens with the content
        // it read.
        let content = self.peers[p].dir.read_to_string(&self.name).unwrap_or_default();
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
                    },
                },
            ))
            .await;
        if !self.peers[p].actor.editor_connections[&(e + 1)].0.owns(&self.path) {
            // The daemon refused (it could not look at the file): the plugin does not share the
            // buffer.
            self.trace.push("the open failed".to_owned());
            self.peers[p].actor.editor_connections.remove(&(e + 1));
            return;
        }
        self.peers[p].editors[e] = Some(EditorClient {
            uri,
            reader,
            pending_read: vec![],
            buffer: content,
            rev_daemon: 0,
            rev_editor: 0,
            inbox: VecDeque::new(),
            to_daemon: VecDeque::new(),
            next_request: 1,
        });
        // Messages sent while handling the open belong to the new editor.
        self.pull(p, e).await;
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
        let del = self.rng.random_range(0..=(len - at).min(3));
        let del = if self.tokens.is_some() { 0 } else { del };
        let n = self.rng.random_range(0..4);
        let ins = self.random_chars(n);
        if let Some(tokens) = &mut self.tokens {
            tokens.from_editors.extend(ins.chars());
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
        ed.buffer = apply_editor_delta(&ed.buffer, &ed_delta);
        ed.to_daemon.push_back((ed.rev_daemon, ed_delta));
        ed.rev_editor += 1;
        self.trace.push(format!("edit {p} at {at} del {del} ins {ins:?}"));
    }

    async fn send_to_daemon(&mut self, p: usize, e: usize) {
        let Some(ed) = self.peers[p].editors[e].as_mut() else {
            return;
        };
        let Some((revision, delta)) = ed.to_daemon.pop_front() else {
            return;
        };
        let id = ed.next_request;
        ed.next_request += 1;
        let uri = ed.uri.clone();
        self.trace.push(format!("deliver edit {p} rev {revision}"));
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
                    },
                },
            ))
            .await;
    }

    async fn apply_one_inbox(&mut self, p: usize, e: usize) {
        let Some(ed) = self.peers[p].editors[e].as_mut() else {
            return;
        };
        let Some((revision, delta)) = ed.inbox.pop_front() else {
            return;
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
            self.peers[p].actor.handle_message(DocMessage::CloseEditorConnection(e + 1)).await;
            return;
        }
        ed.buffer = apply_editor_delta(&ed.buffer, &delta);
        ed.rev_daemon += 1;
        self.trace.push(format!("editor {p} applies rev {revision}"));
    }

    async fn disk_write(&mut self, p: usize) {
        let text = self.random_text();
        let old = self.peers[p].dir.read_to_string(&self.name).unwrap_or_default();
        let new = if self.tokens.is_some() {
            // Like a user's editor saving: the token lands anywhere in the file.
            let at = self.rng.random_range(0..=old.chars().count());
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
        self.peers[p].dir.write(&self.name, &new);
        self.trace.push(format!("disk write {p}: {new:?}"));
        self.peers[p].watcher.push_back(WatcherEventType::Changed);
    }

    fn disk_remove(&mut self, p: usize) {
        if self.peers[p].dir.remove(&self.name) {
            self.trace.push(format!("disk remove {p}"));
            self.peers[p].watcher.push_back(WatcherEventType::Removed);
        }
    }

    fn disk_create(&mut self, p: usize) {
        if !self.peers[p].dir.exists(&self.name) {
            let text = self.random_text();
            self.trace.push(format!("disk create {p}: {text:?}"));
            self.peers[p].dir.write(&self.name, text);
            self.peers[p].watcher.push_back(WatcherEventType::Created);
        }
    }

    /// The file is deleted and written again, as an editor-less tool or `git checkout` does:
    /// the daemon sees the removal first, so the shared file gets a new text (or bytes) object.
    async fn disk_replace(&mut self, p: usize, binary: bool) {
        if self.peers[p].dir.remove("a") {
            self.fire(p, WatcherEventType::Removed).await;
        }
        let content: Vec<u8> = if binary {
            vec![0xff, 0xfe, self.rng.random_range(0..=255)]
        } else {
            self.random_text().into_bytes()
        };
        self.trace.push(format!("replace {p} with {content:?}"));
        self.peers[p].dir.write("a", content);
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
            }))
            .await;
        self.verify_cache("fire");
    }

    async fn close_editor(&mut self, p: usize, e: usize) {
        // The editor's stream is ordered: its edits reach the daemon before the close does.
        if self.tokens.is_some() {
            while self.peers[p].editors[e]
                .as_ref()
                .is_some_and(|ed| !ed.to_daemon.is_empty())
            {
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
            ))
            .await;
        self.peers[p].actor.editor_connections.remove(&(e + 1));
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
            }))
            .await;
        self.verify_cache("watcher");
    }

    /// What peer `p`'s directory holds, for the trace of a failing seed.
    fn trace_disk(&mut self, p: usize, what: &str) {
        if !self.verbose {
            return;
        }
        let dir = &self.peers[p].dir;
        let files: Vec<String> = dir
            .list(".teamtypev")
            .into_iter()
            .filter(|name| name != "doc" && name != "marker-id")
            .map(|name| format!("{name}: {:?}", dir.read_to_string(&format!(".teamtypev/{name}"))))
            .collect();
        let saved = dir.read(".teamtypev/doc").unwrap_or_default();
        let saved_doc = Document::try_load(&saved).unwrap_or_default();
        let saved_text = saved_doc.current_file_content(&self.path);
        self.trace.push(format!(
            "{what} {p}: file {:?}, saved text {saved_text:?}, kept {files:?}",
            dir.read_to_string(&self.name)
        ));
    }

    /// Kills daemon `p` and starts a new one on its directory, as after a crash. With `mid_write`,
    /// the daemon is killed at the moment it would replace a file with a peer's change, after
    /// saving its document.
    async fn kill_restart(&mut self, p: usize, mid_write: bool) {
        self.trace.push(format!("kill {p} mid_write {mid_write}"));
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
        if let Some(tokens) = &mut self.tokens {
            for ed in self.peers[p].editors.iter().flatten() {
                for (_, delta) in &ed.to_daemon {
                    tokens
                        .lost_with_the_editor
                        .extend(delta.0.iter().flat_map(|op| op.replacement.chars()));
                }
            }
        }
        if self.tokens.is_some() {
            // Edits the daemon applied but could not save (saving failed, then the process died)
            // are still in the editor's buffer; the simulation drops the editor.
            let saved = self.peers[p].dir.read(".teamtypev/doc").unwrap_or_default();
            let saved_text = match Document::try_load(&saved).unwrap_or_default().current_file_content(&self.path) {
                Some(Content::String(text)) => text.clone(),
                _ => String::new(),
            };
            let live_text = self.text_with_conflict_copies(p).unwrap_or_default();
            if let Some(tokens) = &mut self.tokens {
                let unsaved: Vec<char> = live_text
                    .chars()
                    .filter(|c| tokens.from_editors.contains(c) && !saved_text.contains(*c))
                    .collect();
                tokens.lost_with_the_editor.extend(unsaved);
            }
        }
        self.trace_disk(p, "killed");
        if self.verbose {
            let actor = self.peers[p].actor.crdt_doc.actor_id();
            self.trace.push(format!("{p} was actor {actor}"));
        }
        self.peers[p].editors = [None, None];
        self.peers[p].watcher.clear();
        self.peers[p].git = false;
        for q in 0..self.peers.len() {
            self.wire[p][q].clear();
            self.wire[q][p].clear();
            self.states[p][q] = SyncState::new();
            self.states[q][p] = SyncState::new();
        }
        // The new process starts on a working disk.
        sandbox::fault::disarm();
        if std::env::var_os("RACE_DEBUG").is_some() {
            let dir = &self.peers[p].dir;
            let saved = dir.read(".teamtypev/doc").unwrap_or_default();
            let disk = dir.read_to_string(&self.name);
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
            self.trace_disk(p, "after the death of the restart");
        }
        self.peers[p].actor = peer_actor_with(&self.peers[p].dir, p == 0, false, true);
        self.verified_heads[p] = None;
        if self.verbose {
            let shared = self.peers[p].actor.current_file_content(&self.path);
            let disk = self.peers[p].dir.read_to_string(&self.name);
            let actor = self.peers[p].actor.crdt_doc.actor_id();
            self.trace.push(format!("restarted {p} as actor {actor}: shared {shared:?} disk {disk:?}"));
        }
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
                })
                .await;
            let _ = finished_rx.await;
            self.peers[p].git = false;
            return;
        };
        self.peers[p].actor.handle_message(message).await;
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
            self.peers[p].actor.handle_message(DocMessage::Persist).await;
            self.peers[p].actor.handle_message(DocMessage::RescanFiles).await;
        } else {
            self.trace.push(format!("saving fails {p}"));
            self.peers[p].actor.persist_successes_left = Some(0);
        }
    }

    /// Every Git command ends and saving works, so that the daemons can settle.
    async fn end_faults(&mut self) {
        if let Some((_, Armed::Program(program))) = self.armed_peer.clone() {
            locked(&program).finish();
        }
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
            self.peers[p].actor.handle_message(DocMessage::RescanFiles).await;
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
            ))
            .await;
    }

    /// Whether another program is in the middle of changing peer `p`'s file in steps.
    fn program_active(&self, p: usize) -> bool {
        matches!(&self.armed_peer, Some((q, Armed::Program(program))) if *q == p && !locked(program).done)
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

    /// Like `arm_fault_at_any_point`, with failing looks and programs that act in steps.
    fn arm_fault_or_program(&mut self) {
        use sandbox::fault::Action;
        let p = self.rng.random_range(0..self.peers.len());
        let after = self.rng.random_range(0..40);
        let choice = self.rng.random_range(0..8);
        let (armed, action) = match choice {
            0 => (Armed::Failure, Action::Fail),
            1 => (Armed::Crash, Action::Crash),
            2 if self.failing_looks => (Armed::FailedLook, Action::FailLook),
            2 => (Armed::Failure, Action::Fail),
            4..=7 if self.programs => {
                let Medium::Sim(disk) = self.peers[p].dir.medium.clone() else {
                    panic!("programs act on the in-memory disk");
                };
                let token = self.tokens.as_mut().expect("a world with tokens").fresh();
                let mut kind = match self.rng.random_range(0..3) {
                    0 => Rewrite::TruncateThenWrite,
                    1 => Rewrite::UnlinkThenCreate,
                    _ => Rewrite::AppendLater,
                };
                // To look at one kind alone: `RACE_KIND=truncate|unlink|append`.
                match std::env::var("RACE_KIND").as_deref() {
                    Ok("truncate") => kind = Rewrite::TruncateThenWrite,
                    Ok("unlink") => kind = Rewrite::UnlinkThenCreate,
                    Ok("append") => kind = Rewrite::AppendLater,
                    _ => {}
                }
                let at = self.rng.random_range(0..1000);
                let gaps: Vec<usize> = repeat_with(|| self.rng.random_range(0..8)).take(3).collect();
                let program = Arc::new(std::sync::Mutex::new(Program::new(disk, &self.name, kind, token, at)));
                self.trace.push(format!("arm program {kind:?} of {token:?} at disk access {after} of {p}, gaps {gaps:?}"));
                sandbox::fault::arm_at_any_point(
                    self.peers[p].dir.path(),
                    after,
                    program_action(program.clone(), self.peers[p].dir.path().to_path_buf(), gaps),
                );
                self.armed_peer = Some((p, Armed::Program(program)));
                return;
            }
            _ => {
                let token = self.tokens.as_mut().expect("a world with tokens").fresh();
                let (dir, name) = (self.peers[p].dir.medium.clone(), self.name.clone());
                let at = self.rng.random_range(0..1000);
                (Armed::Outside(token), Action::Outside(Box::new(move || outside_insert(&dir, &name, token, at))))
            }
        };
        self.trace.push(format!("arm {} at disk access {after} of {p}", match &armed {
            Armed::FailedLook => "failing look".to_owned(),
            Armed::Failure => "failure".to_owned(),
            Armed::Crash => "crash".to_owned(),
            Armed::Outside(token) => format!("outside write of {token:?}"),
            Armed::Program(_) => unreachable!("armed above"),
        }));
        sandbox::fault::arm_at_any_point(self.peers[p].dir.path(), after, action);
        self.armed_peer = Some((p, armed));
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
                let (dir, name) = (self.peers[p].dir.medium.clone(), self.name.clone());
                let at = self.rng.random_range(0..1000);
                (Armed::Outside(token), Action::Outside(Box::new(move || outside_insert(&dir, &name, token, at))))
            }
        };
        self.trace.push(format!("arm {} at disk access {after} of {p}", match armed {
            Armed::Failure => "failure".to_owned(),
            Armed::Crash => "crash".to_owned(),
            Armed::Outside(token) => format!("outside write of {token:?}"),
            Armed::FailedLook | Armed::Program(_) => unreachable!("not armed here"),
        }));
        sandbox::fault::arm_at_any_point(self.peers[p].dir.path(), after, action);
        self.armed_peer = Some((p, armed));
    }

    /// After a step: a fault that went off ends the process (a crash), or just failed one change.
    async fn settle_io_fault(&mut self) {
        let Some((p, armed)) = self.armed_peer.clone() else {
            return;
        };
        if let Armed::Program(program) = &armed {
            let (events, log, done, deletion_merged, restored, may_be_lost) = {
                let mut program = locked(program);
                (
                    std::mem::take(&mut program.events),
                    std::mem::take(&mut program.log),
                    program.done,
                    program.deletion_merged,
                    program.restored.clone(),
                    program.may_be_lost.clone(),
                )
            };
            self.peers[p].watcher.extend(events);
            self.trace.extend(log.into_iter().map(|line| format!("outside program at {p}: {line}")));
            if let Some(tokens) = &mut self.tokens {
                tokens.deletion_merged |= deletion_merged;
                for token in restored {
                    tokens.reinserted.entry(token).or_default().insert(p);
                }
            }
            if done {
                if let Some(tokens) = &mut self.tokens {
                    tokens.lost_with_the_editor.extend(may_be_lost);
                }
                sandbox::fault::disarm();
                self.armed_peer = None;
            }
            return;
        }
        if !sandbox::fault::fired() {
            return;
        }
        sandbox::fault::disarm();
        self.armed_peer = None;
        match armed {
            Armed::Crash => self.kill_restart(p, false).await,
            Armed::Failure => self.trace.push(format!("a disk change of {p} failed")),
            Armed::FailedLook => {
                self.trace.push(format!("a look of {p} failed"));
                // What was typed or written so far may be there twice afterwards: see the
                // field.
                if let Some(tokens) = &mut self.tokens {
                    let seen = tokens.inserted.clone();
                    tokens.look_failed_with.extend(seen);
                }
            }
            Armed::Outside(token) => {
                self.trace.push(format!("outside write of {token:?} landed at {p}"));
                self.peers[p].watcher.push_back(WatcherEventType::Changed);
            }
            Armed::Program(_) => unreachable!("settled above"),
        }
    }

    async fn step(&mut self) {
        if self.io_faults && self.armed_peer.is_none() && self.rng.random_range(0..12) == 0 {
            if self.programs || self.failing_looks {
                self.arm_fault_or_program();
            } else if self.any_point_faults {
                self.arm_fault_at_any_point();
            } else {
                self.arm_io_fault();
            }
        }
        if self.programs && self.rng.random_range(0..6) == 0 {
            // The other program is not tied to the daemon's steps: it also acts between them.
            if let Some((_, Armed::Program(program))) = self.armed_peer.clone() {
                locked(&program).step();
            }
        }
        self.step_without_io_faults().await;
        self.settle_io_fault().await;
        if std::env::var_os("RACE_TRACE_TEXT").is_some() {
            for p in 0..self.peers.len() {
                let shared = self.peers[p].actor.current_file_content(&self.path);
                let disk = self.peers[p].dir.read_to_string(&self.name);
                let record = self.peers[p].actor.disk_content.get(&self.path).map(|b| String::from_utf8_lossy(b).into_owned());
                self.trace.push(format!("    [{p}] shared {shared:?} disk {disk:?} record {record:?}"));
            }
        }
    }

    async fn step_without_io_faults(&mut self) {
        if self.hostile && self.rng.random_range(0..5) == 0 {
            let (p, e) = (self.rng.random_range(0..self.peers.len()), self.rng.random_range(0..2));
            self.hostile_message(p, e).await;
            self.verify_cache("hostile message");
            self.check_inside();
            return;
        }
        if self.faults && self.rng.random_range(0..20) == 0 {
            self.toggle_fault().await;
            return;
        }
        if self.persist && self.rng.random_range(0..25) == 0 {
            let p = self.rng.random_range(0..self.peers.len());
            // A crash while saving fails would lose changes already sent to peers, which is
            // what a full disk costs; not what this checks.
            if self.peers[p].actor.persist_successes_left.is_none() {
                let mid_write = self.rng.random_bool(0.5);
                self.kill_restart(p, mid_write).await;
            }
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
                self.pull(p, e).await;
                self.apply_one_inbox(p, e).await;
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
            // One other program at a time writes a peer's file: two that write at offsets of the
            // same file leave bytes no text can be made of.
            10 if self.disk_writes && !self.creations_only && !self.program_active(p) => self.disk_write(p).await,
            11 if self.disk_writes => self.watcher(p).await,
            12 if self.disk_writes && self.tokens.is_none() => self.disk_remove(p),
            13 if self.disk_writes && !self.program_active(p) => self.disk_create(p),
            14 if self.disk_writes => self.close_editor(p, e).await,
            15 | 16 if self.replace && !self.program_active(p) => {
                let binary = self.rng.random_range(0..4) == 0;
                self.disk_replace(p, binary).await;
            }
            _ => {}
        }
        self.verify_cache(&format!("step {}", self.trace.last().cloned().unwrap_or_default()));
        self.check_inside();
        // The persister task saves the document after every change; a crash within its latency
        // loses the changes a daemon made since (none of them reached a peer).
        if self.persist {
            for peer in &mut self.peers {
                peer.actor.handle_message(DocMessage::Persist).await;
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
            for (id, (conn, _)) in &actor.editor_connections {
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
                    self.pull(p, e).await;
                    if self.peers[p].editors[e]
                        .as_ref()
                        .is_some_and(|c| !c.to_daemon.is_empty())
                    {
                        self.send_to_daemon(p, e).await;
                        busy = true;
                    }
                    self.pull(p, e).await;
                    while self.peers[p].editors[e]
                        .as_ref()
                        .is_some_and(|c| !c.inbox.is_empty())
                    {
                        self.apply_one_inbox(p, e).await;
                        busy = true;
                    }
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
                && self.peers[p].dir.exists(&self.name) {
                    return Err(format!("peer {p}: file removed in crdt but on disk"));
                }
            if self.replace
                && let Some(Content::Bytes(bytes)) = &cache
                && self.peers[p].editors.iter().all(Option::is_none)
            {
                let disk = self.peers[p].dir.read("a").unwrap_or_default();
                if &disk != bytes {
                    return Err(format!("peer {p}: disk {disk:?} != crdt bytes {bytes:?}"));
                }
            }
            if let Some(Content::String(text)) = &cache {
                for e in 0..2 {
                    if let Some(ed) = &self.peers[p].editors[e]
                        && self.peers[p].actor.editor_connections[&(e + 1)].0.owns(&self.path)
                        && &ed.buffer != text
                    {
                        let ot = self.peers[p].actor.editor_connections[&(e + 1)]
                            .0
                            .debug_ot(&self.path);
                        return Err(format!("peer {p} editor {e}: editor {:?} != crdt {text:?}; rev_daemon {} rev_editor {} ot {ot}", ed.buffer, ed.rev_daemon, ed.rev_editor));
                    }
                }
                // The daemon only keeps the disk of files no editor owns in step.
                if !self.replace && self.peers[p].editors.iter().any(Option::is_some) {
                    continue;
                }
                // A file the user deleted under an open editor stays deleted while its text is empty.
                let disk = self.peers[p]
                    .dir
                    .read_to_string(&self.name)
                    .or_else(|| text.is_empty().then(String::new))
                    .ok_or_else(|| format!("peer {p}: disk: no such file"))?;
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
        let texts = self.file_texts(p)?;
        Some(texts.concat())
    }

    /// The shared text of the file and, one by one, those of its conflict copies.
    fn file_texts(&mut self, p: usize) -> Option<Vec<String>> {
        let name = self.name.clone();
        let actor = &mut self.peers[p].actor;
        let mut texts: Option<Vec<String>> = match actor.current_file_content(&self.path) {
            Some(Content::String(text)) => Some(vec![text.clone()]),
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
                texts.get_or_insert_with(Vec::new).push(copied.clone());
            }
        }
        texts
    }

    /// How often `token` is in the texts of peer `p`, the conflict copies included.
    fn token_count(&mut self, p: usize, token: char) -> Option<usize> {
        let texts = self.file_texts(p)?;
        Some(texts.iter().map(|text| text.chars().filter(|c| *c == token).count()).sum())
    }

    /// A character that a daemon's text or file holds twice: an edit applied twice.
    fn duplicated_token(&mut self) -> Option<String> {
        self.tokens.as_ref()?;
        for p in 0..self.peers.len() {
            let on_disk = self.peers[p].dir.read_to_string(&self.name);
            let shared = self.text_with_conflict_copies(p);
            let inserted = self.tokens.as_ref()?.inserted.clone();
            if let Some(text) = &shared
                && let Some(token) = inserted
                    .iter()
                    .find(|token| {
                    let peers = self.peers.len();
                    let most = self.tokens.as_ref().map_or(1, |tokens| tokens.most_copies(**token, peers));
                    self.token_count(p, **token).is_some_and(|n| n > most)
                })
            {
                return Some(format!("peer {p}: shared text {text:?} holds {token:?} twice"));
            }
            if let Some(text) = on_disk
                && let Some(token) = inserted
                    .iter()
                    .find(|token| {
                        let most = self.tokens.as_ref().map_or(1, |tokens| tokens.most_copies(**token, self.peers.len()));
                        text.chars().filter(|c| c == *token).count() > most
                    })
            {
                return Some(format!("peer {p}: file {text:?} holds {token:?} twice"));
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
            let inserted = self.tokens.as_ref().expect("checked above").inserted.clone();
            for token in &inserted {
                let n = self.token_count(p, *token).unwrap_or(0);
                let tokens = self.tokens.as_ref().expect("checked above");
                let lost_ok = tokens.deletion_merged || tokens.lost_with_the_editor.contains(token);
                if n > tokens.most_copies(*token, self.peers.len()) || (n == 0 && !lost_ok) {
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
    kind: DiskKind,
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
) -> Result<(), String> {
    run_token_seed_with(kind, seed, peers, steps, persist, initial_file, false).await
}

async fn run_token_seed_with(
    kind: DiskKind,
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
    faults: bool,
) -> Result<(), String> {
    run_token_seed_full(kind, seed, peers, steps, persist, initial_file, faults, false).await
}

async fn run_any_point_seed(kind: DiskKind, seed: u64) -> Result<(), String> {
    let initial_file = !seed.to_string().starts_with("29");
    run_token_world(kind, seed, 3, 100, true, initial_file, true, true, true).await
}

#[expect(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
async fn run_token_seed_full(
    kind: DiskKind,
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
    faults: bool,
    io_faults: bool,
) -> Result<(), String> {
    run_token_world(kind, seed, peers, steps, persist, initial_file, faults, io_faults, false).await
}

#[expect(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
async fn run_token_world(
    kind: DiskKind,
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
    faults: bool,
    io_faults: bool,
    any_point_faults: bool,
) -> Result<(), String> {
    run_token_world_with(kind, seed, peers, steps, persist, initial_file, faults, io_faults, any_point_faults, |_| {})
        .await
}

/// The any-point world with other programs that act in steps and with failing looks, on the
/// in-memory disk.
async fn run_program_seed(seed: u64, programs: bool, failing_looks: bool) -> Result<(), String> {
    let initial_file = !seed.to_string().starts_with("29");
    run_token_world_with(DiskKind::Sim, seed, 3, 100, true, initial_file, true, true, true, |w| {
        w.programs = programs;
        w.failing_looks = failing_looks;
    })
    .await
}

#[expect(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
async fn run_token_world_with(
    kind: DiskKind,
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    initial_file: bool,
    faults: bool,
    io_faults: bool,
    any_point_faults: bool,
    configure: impl FnOnce(&mut World),
) -> Result<(), String> {
    let mut w = World::on(kind, seed, peers, "a", initial_file, persist).await;
    w.io_faults = io_faults;
    w.any_point_faults = any_point_faults;
    w.disk_writes = true;
    w.creations_only = std::env::var_os("RACE_CREATIONS_ONLY").is_some();
    w.faults = faults;
    w.verbose = true;
    w.tokens = Some(Tokens::default());
    configure(&mut w);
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

/// How many seeds of a world run on the real disk: `RACE_SEEDS` overrides `default`.
fn seed_count(default: u64) -> u64 {
    std::env::var("RACE_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

/// How many seeds of a world run on the in-memory disk: `RACE_SIM_SEEDS`, else `RACE_SEEDS`,
/// overrides `default`.
fn sim_seed_count(default: u64) -> u64 {
    std::env::var("RACE_SIM_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| seed_count(default))
}

/// A test of a world on the real disk (the cross-check, with `$real` seeds) and a test of it on
/// the in-memory disk (with `$sim` seeds, from the same first seed on).
macro_rules! on_both_disks {
    ($real_test:ident, $sim_test:ident, $world:ident, $real:expr, $sim:expr) => {
        #[tokio::test]
        async fn $real_test() {
            $world(DiskKind::Real, seed_count($real)).await;
        }

        #[tokio::test]
        async fn $sim_test() {
            $world(DiskKind::Sim, sim_seed_count($sim)).await;
        }
    };
}

async fn two_peers_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_token_seed(kind, 20_000 + seed, 2, 60, false, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    no_edit_is_lost_or_applied_twice_two_peers,
    no_edit_is_lost_or_applied_twice_two_peers_in_memory,
    two_peers_world,
    60,
    120
);

async fn three_peers_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_token_seed(kind, 21_000 + seed, 3, 80, false, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    no_edit_is_lost_or_applied_twice_three_peers,
    no_edit_is_lost_or_applied_twice_three_peers_in_memory,
    three_peers_world,
    40,
    80
);

async fn creation_world(kind: DiskKind, seeds: u64) {
    let first = std::env::var("RACE_FIRST").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    for seed in first..first + seeds {
        if let Err(e) = run_token_seed(kind, 22_000 + seed, 3, 60, false, false).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    no_edit_is_lost_when_peers_create_the_file_concurrently,
    no_edit_is_lost_when_peers_create_the_file_concurrently_in_memory,
    creation_world,
    60,
    120
);

async fn git_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_token_seed_with(kind, 24_000 + seed, 3, 120, true, true, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    no_edit_is_lost_with_git_commands_and_failing_saves,
    no_edit_is_lost_with_git_commands_and_failing_saves_in_memory,
    git_world,
    60,
    120
);

/// Editors that send arbitrary messages between ordinary editing: no daemon crashes, writes
/// outside its directory, or breaks its invariants, and all copies still agree afterwards.
async fn hostile_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        let mut w = World::on(kind, 25_000 + seed, 2, "a", true, true).await;
        w.disk_writes = true;
        w.hostile = true;
        for _ in 0..80 {
            w.step().await;
        }
        w.end_faults().await;
        w.quiesce().await;
        let outside = w.peers[0].dir.path().parent().unwrap().join("escape-hostile-sim");
        assert!(!outside.exists(), "seed {seed}: a path outside the directory was written");
        let fail = |w: &World, e: String| format!("{kind:?} seed {seed}: {e}\ntrace:\n{}", w.trace.join("\n"));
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
on_both_disks!(
    hostile_editor_messages_do_not_crash_or_corrupt_the_daemon,
    hostile_editor_messages_do_not_crash_or_corrupt_the_daemon_in_memory,
    hostile_world,
    80,
    160
);

/// Peers create the file concurrently while daemons are killed and restarted: the text that a
/// peer's file displaces is saved in a file of its own, in the same change that displaces it.
async fn creation_and_restart_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_token_seed(kind, 26_000 + seed, 3, 90, true, false).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    no_edit_is_lost_when_peers_create_the_file_and_daemons_restart,
    no_edit_is_lost_when_peers_create_the_file_and_daemons_restart_in_memory,
    creation_and_restart_world,
    60,
    120
);

/// A change of the disk fails, or the daemon dies, at a random one of its changes of the disk
/// (the document's save, a file's replacement, the pending record, ...): nothing sent to a peer,
/// no edit of an editor that reached the daemon, is lost or applied twice.
async fn failing_change_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_token_seed_full(kind, 27_000 + seed, 3, 100, true, true, true, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    no_edit_is_lost_at_any_failing_or_crashing_disk_change,
    no_edit_is_lost_at_any_failing_or_crashing_disk_change_in_memory,
    failing_change_world,
    80,
    160
);

async fn restart_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_token_seed(kind, 23_000 + seed, 3, 90, true, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    no_edit_is_lost_when_daemons_are_killed_and_restarted,
    no_edit_is_lost_when_daemons_are_killed_and_restarted_in_memory,
    restart_world,
    60,
    120
);

// Seeds that failed before the fixes: 23033 (a change merged from a file was sent to a peer
// before it was saved; the crash lost it here, the restart merged the same text again, and both
// copies survived) and 23102 (a crash with an editor open dropped the record of a peer's change
// the file did not have yet, and the restart deleted that change for everyone).
#[tokio::test]
async fn crash_regression_seeds() {
    for kind in [DiskKind::Real, DiskKind::Sim] {
        for seed in [23_033, 23_102] {
            if let Err(e) = run_token_seed(kind, seed, 3, 90, true, true).await {
                panic!("{kind:?}: {e}");
            }
        }
    }
}

#[tokio::test]
async fn fault_regression_seeds() {
    for kind in [DiskKind::Real, DiskKind::Sim] {
        for seed in [25_218] {
            if let Err(e) = run_token_seed_with(kind, seed, 3, 120, true, true, true).await {
                panic!("{kind:?}: {e}");
            }
        }
    }
}

async fn run_seed(kind: DiskKind, seed: u64, peers: usize, steps: usize, disk_writes: bool) -> Result<(), String> {
    run_seed_with(kind, seed, peers, steps, disk_writes, false).await
}

async fn run_seed_with(
    kind: DiskKind,
    seed: u64,
    peers: usize,
    steps: usize,
    disk_writes: bool,
    replace: bool,
) -> Result<(), String> {
    let mut w = World::on(kind, seed, peers, "a", true, false).await;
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
                let d = w.peers[p].dir.read_to_string(&w.name);
                let heads = w.peers[p].actor.crdt_doc.get_heads();
                let files = w.peers[p].actor.crdt_doc.files();
                w.trace.push(format!("round {round} peer {p}: crdt {c:?} disk {d:?} editor {} heads {heads:?} files {files:?}", w.peers[p].editors.iter().any(Option::is_some)));
            }
        }
        return Err(format!("seed {seed}: sync did not settle\ntrace:\n{}", w.trace.join("\n")));
    }
    w.check().map_err(|e| format!("seed {seed}: {e}\ntrace:\n{}", w.trace.join("\n")))
}

async fn interleavings_two_peers_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_seed(kind, seed, 2, 60, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    random_interleavings_converge_two_peers,
    random_interleavings_converge_two_peers_in_memory,
    interleavings_two_peers_world,
    60,
    120
);

async fn interleavings_three_peers_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_seed(kind, 1000 + seed, 3, 80, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    random_interleavings_converge_three_peers,
    random_interleavings_converge_three_peers_in_memory,
    interleavings_three_peers_world,
    40,
    80
);

async fn replacements_two_peers_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_seed_with(kind, 5000 + seed, 2, 70, true, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    random_replacements_converge_two_peers,
    random_replacements_converge_two_peers_in_memory,
    replacements_two_peers_world,
    150,
    300
);

async fn replacements_three_peers_world(kind: DiskKind, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run_seed_with(kind, 8000 + seed, 3, 90, true, true).await {
            panic!("{kind:?}: {e}");
        }
    }
}
on_both_disks!(
    random_replacements_converge_three_peers,
    random_replacements_converge_three_peers_in_memory,
    replacements_three_peers_world,
    100,
    200
);

// Seeds that failed before the fixes: 8067 (a text object that lost a concurrent replacement
// becomes visible when the winner is deleted, with none of its text reported as patches, so
// the cache stayed empty) and 8189 (a deletion under an open editor lost against a peer's
// text and the surviving text was never written back to disk), 8789 (concurrent binary
// replacements: the cache took the losing value).
#[tokio::test]
async fn replacement_regression_seeds() {
    for kind in [DiskKind::Real, DiskKind::Sim] {
        for seed in [8067, 8189, 8789] {
            if let Err(e) = run_seed_with(kind, seed, 3, 90, true, true).await {
                panic!("{kind:?}: {e}");
            }
        }
    }
}

#[tokio::test]
#[tracing_test::traced_test]
async fn single_seed_debug() {
    let Some(seed) = std::env::var("RACE_SEED").ok().and_then(|s| s.parse().ok()) else {
        return;
    };
    let peers = std::env::var("RACE_PEERS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    let steps = std::env::var("RACE_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(80);
    if let Err(e) = run_seed(disk_kind_from_env(), seed, peers, steps, true).await {
        panic!("{e}");
    }
}

/// The disk a single-seed re-run uses: `RACE_DISK=sim` for the in-memory disk.
fn disk_kind_from_env() -> DiskKind {
    if std::env::var("RACE_DISK").is_ok_and(|disk| disk == "sim") {
        DiskKind::Sim
    } else {
        DiskKind::Real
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
async fn any_point_world(kind: DiskKind, seeds: u64) {
    sweep_any_point_seeds(kind, 28_000, seeds).await;
}
on_both_disks!(
    no_edit_is_lost_at_any_point_of_disk_access,
    no_edit_is_lost_at_any_point_of_disk_access_in_memory,
    any_point_world,
    60,
    120
);

/// The same, with peers that create the file concurrently.
async fn any_point_creation_world(kind: DiskKind, seeds: u64) {
    sweep_any_point_seeds(kind, 29_000, seeds).await;
}
on_both_disks!(
    no_edit_is_lost_at_any_point_of_disk_access_when_peers_create_the_file,
    no_edit_is_lost_at_any_point_of_disk_access_when_peers_create_the_file_in_memory,
    any_point_creation_world,
    40,
    80
);

/// Runs seeds from `first` on (after a thousand, from `first` times a thousand on) and reports
/// all that fail. Seeds whose number starts with 29 start without the file.
async fn sweep_any_point_seeds(kind: DiskKind, first: u64, count: u64) {
    let mut failures = vec![];
    for n in 0..count {
        let seed = if n < 1000 { first + n } else { first * 1000 + n };
        if let Err(e) = run_any_point_seed(kind, seed).await {
            failures.push(e);
        }
    }
    if let Some(first) = failures.first() {
        let heads: Vec<&str> = failures.iter().filter_map(|e| e.lines().next()).collect();
        panic!("{kind:?}: {} seeds failed:\n{}\n\n{first}", failures.len(), heads.join("\n"));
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
/// Seed 28653 (in-memory disk): the daemon died after creating the staged file of a replacement
/// and before filling it; the restart took the empty file for a user's text and deleted the
/// shared text.
#[tokio::test]
async fn any_point_regression_seeds() {
    for kind in [DiskKind::Real, DiskKind::Sim] {
        for seed in [28_365, 28_892, 29_002, 29_008, 29_026, 28_653] {
            if let Err(e) = run_any_point_seed(kind, seed).await {
                panic!("{kind:?}: {e}");
            }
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
    if let Err(e) = run_any_point_seed(disk_kind_from_env(), seed).await {
        panic!("{e}");
    }
}

/// Re-runs one seed of the disk-fault world: `RACE_SEED=27005 cargo test seed_of_the_disk_fault_world`.
#[tokio::test]
async fn seed_of_the_disk_fault_world() {
    let Some(seed) = std::env::var("RACE_SEED").ok().and_then(|s| s.parse().ok()) else {
        return;
    };
    if let Err(e) = run_token_seed_full(disk_kind_from_env(), seed, 3, 100, true, true, true, true).await {
        panic!("{e}");
    }
}

/// Seed 23371 of the creation world rewrites a file on disk while a peer replaced the base. With
/// `dissimilar::diff` the rewrite repeated a character of the old text; the exact diff does not.
#[tokio::test]
async fn rewriting_a_file_on_disk_repeats_no_character_of_the_old_text() {
    for kind in [DiskKind::Real, DiskKind::Sim] {
        if let Err(e) = run_token_seed(kind, 23_371, 3, 60, false, false).await {
            panic!("{kind:?}: {e}");
        }
    }
}

/// A tool empties the shared file on one peer's disk, again and again. Everything typed before
/// stays readable in the history of every peer; the wiping peer's trash holds the text that was
/// lost, and never grows past its bounds.
#[tokio::test]
async fn emptied_files_stay_in_the_history_and_the_trash_stays_bounded() {
    let mut kept_in_trash = 0;
    for seed in 0..seed_count(3) {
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
    }
    assert!(kept_in_trash > 20, "the world should empty big files; only {kept_in_trash}");
}

/// Runs `count` seeds from `first` of the world with other programs that act in steps
/// (`programs`) and failing looks (`looks`), on the in-memory disk, and reports all that fail.
/// Seeds whose number starts with 29 start without the file.
async fn sweep_program_seeds(first: u64, count: u64, programs: bool, looks: bool) {
    let mut failures = vec![];
    for seed in first..first + count {
        if let Err(e) = run_program_seed(seed, programs, looks).await {
            failures.push(e);
        }
    }
    if let Some(one) = failures.first() {
        let heads: Vec<&str> = failures.iter().filter_map(|e| e.lines().next()).collect();
        panic!("{} seeds failed:\n{}\n\n{one}", failures.len(), heads.join("\n"));
    }
}

/// Another program rewrites the file in steps with the daemon's disk access in between: it
/// empties it and writes the text in two parts, removes it and makes it again, or keeps it open
/// and appends later, after the daemon replaced the file. No edit is lost or applied twice,
/// except what `Tokens` and `Program` say no daemon can keep.
#[tokio::test]
async fn no_edit_is_lost_when_another_program_rewrites_the_file_in_steps() {
    sweep_program_seeds(2_000, sim_seed_count(100), true, false).await;
}

#[tokio::test]
async fn no_edit_is_lost_when_another_program_rewrites_a_file_that_peers_create() {
    sweep_program_seeds(290_000, sim_seed_count(60), true, false).await;
}

/// A look at the disk (a read, a stat) fails at any point of the daemon's disk access.
#[tokio::test]
async fn no_edit_is_lost_when_a_look_at_the_disk_fails() {
    sweep_program_seeds(40_000, sim_seed_count(100), false, true).await;
}

#[tokio::test]
async fn no_edit_is_lost_when_a_look_at_the_disk_fails_and_peers_create_the_file() {
    sweep_program_seeds(290_000, sim_seed_count(60), false, true).await;
}

/// Re-runs seeds of those worlds: `RACE_FIRST=295412 RACE_SIM_SEEDS=1 RACE_LOOKS=1 cargo test
/// rerun_program_seeds -- --nocapture` (and `RACE_PROGRAMS=1`; `RACE_KIND=truncate|unlink|append`
/// restricts the programs; `RACE_TRACE_TEXT=1` adds the texts of every peer after each step to
/// the trace).
#[tokio::test]
async fn rerun_program_seeds() {
    let Some(first) = std::env::var("RACE_FIRST").ok().and_then(|s| s.parse::<u64>().ok()) else {
        return;
    };
    let (programs, looks) = (std::env::var_os("RACE_PROGRAMS").is_some(), std::env::var_os("RACE_LOOKS").is_some());
    sweep_program_seeds(first, sim_seed_count(1), programs, looks).await;
}

/// Seed 295412 of the look world with peers that create the file: open, and still to explain.
/// An editor opened the file while a look failed, an outside write followed, the daemon died
/// at the swap of a peer's file (the file displaced, the outside write merged and saved), and
/// the restart merged the outside write a second time: the pending record's base was still the
/// text from before it. The same run with a failing change instead of the failing look passes.
#[tokio::test]
#[ignore = "open: a character twice after a failing look, an outside write and a death"]
async fn open_seed_of_the_look_world() {
    run_program_seed(295_412, false, true).await.unwrap();
}

/// A file that another program made and the daemon has not seen, and a peer's file of the same
/// name arriving. The daemon swaps the peer's text in and keeps the other program's file until
/// the merge of both is saved; it dies at any point of that. Both texts are in the shared text
/// after the restart, whichever point it died at.
async fn death_while_swapping_in_a_peers_file(kind: DiskKind) {
    for after in 0..60 {
        let mut w = World::on(kind, 7, 2, "a", false, true).await;
        w.tokens = Some(Tokens::default());
        w.peers[0].dir.write("a", "mine\n");
        w.peers[1].dir.write("a", "yours\n");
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
            "{kind:?}, died at point {after} (died: {died}): {text:?}\n{}",
            w.trace.join("\n")
        );
    }
}

#[tokio::test]
async fn a_death_while_swapping_in_a_peers_file_keeps_the_unseen_file() {
    for kind in [DiskKind::Real, DiskKind::Sim] {
        death_while_swapping_in_a_peers_file(kind).await;
    }
}

/// A look at the disk that fails while the daemon reads its marker id (a read error, not a
/// missing file) must not make it save another id over the one in the file: the changes in its
/// saved document carry that id, and the next start would be another author than they are, so
/// that text it made would no longer be copied to a file of its own when peers create the same
/// file concurrently.
#[test]
fn a_failing_read_of_the_marker_id_keeps_the_saved_id() {
    for kind in [DiskKind::Real, DiskKind::Sim] {
        let dir = Dir::new(kind, 1, 0);
        let disk = dir.disk();
        dir.mkdir(".teamtypev");
        let marker = format!("0123456789abcdef\n{}", disk.canonical_base().display());
        dir.write(".teamtypev/marker-id", &marker);
        sandbox::fault::arm_at_any_point(dir.path(), 0, sandbox::fault::Action::FailLook);
        let id = load_marker_owner(&*disk);
        assert!(sandbox::fault::disarm(), "{kind:?}: the look did not fail");
        assert_ne!(id, "0123456789abcdef");
        assert_eq!(dir.read_to_string(".teamtypev/marker-id").as_deref(), Some(marker.as_str()), "{kind:?}");
        assert_eq!(load_marker_owner(&*disk), "0123456789abcdef", "{kind:?}");
    }
}
