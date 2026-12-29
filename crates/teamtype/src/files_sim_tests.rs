// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! 🧑 "exploit the pure core for reproducibility e.g. simulation tests"
//!
//! Seeded simulation of `files.rs` with the real rules, store, document and folder: a daemon that
//! may first join, a peer, an editor that sends each edit again until it is answered, and other
//! programs that save as real ones do, in several steps. Their steps come also between any two
//! accesses of the disk. There, a write or a look may also fail, or the daemon be killed.
//!
//! The judge knows nothing of the rules. Everyone types characters that nobody typed before. In the
//! end each of them is there exactly once, unless someone deleted it.
//!
//! `SIM_SEEDS=from..to` runs other seeds, `SIM_ONLY` one kind of outside action (`Kind`); a failure
//! names its seed.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

use automerge::sync::State as SyncState;
use rand::{RngExt, SeedableRng, rngs::StdRng};

use crate::document::{Content, Document};
use crate::files::Files;
use crate::path::RelativePath;
use crate::sandbox::{self, fault};

const PATHS: [&str; 2] = ["a.txt", "sub/b.txt"];

/// What other programs do to a file, or to the daemon's own files.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    // In one step:
    InsertInPlace,
    InsertByRename,
    DeleteOne,
    DeleteFile,
    MakeBinary,
    // In several steps; the program ends within a moment:
    /// Renames the file away, creates it, writes it: Vim with a backup.
    RenameAside,
    /// Truncates the file, then writes it: shells, Neovim, VS Code.
    Truncate,
    // For as long as it likes:
    /// `program >> file`
    Append,
    // Not to a shared file:
    DeleteStaged,
    /// A copy or a restore, while no daemon runs: other inode numbers.
    RenumberStaged,
    SecondDaemon,
}

const KINDS: [(Kind, u32); 11] = [
    (Kind::InsertInPlace, 6),
    (Kind::InsertByRename, 6),
    (Kind::DeleteOne, 2),
    (Kind::DeleteFile, 1),
    (Kind::MakeBinary, 1),
    (Kind::RenameAside, 6),
    (Kind::Truncate, 6),
    (Kind::Append, 6),
    (Kind::DeleteStaged, 1),
    (Kind::RenumberStaged, 3),
    (Kind::SecondDaemon, 1),
];

/// A program between two steps.
enum Job {
    /// It renamed the file away; what it will write.
    Create(String),
    /// It truncated the file through this handle; what it will write.
    Fill(File, String),
    Append(File),
}

impl Job {
    /// Whether the program is in the middle of a save, which takes only a moment.
    const fn is_brief(&self) -> bool {
        !matches!(self, Self::Append(_))
    }
}

/// The other programs, and what the judge knows: who typed what, and what someone deleted.
#[derive(Default)]
struct Others {
    n_typed: u32,
    deleted: HashSet<char>,
    jobs: HashMap<RelativePath, Job>,
    daemon_runs: bool,
    log: Vec<String>,
    seen: BTreeMap<String, usize>,
}

fn insert(text: &str, token: char, at: usize) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    chars.insert(at % (chars.len() + 1), token);
    chars.into_iter().collect()
}

fn lossy(bytes: &[u8]) -> std::borrow::Cow<'_, str> {
    String::from_utf8_lossy(bytes)
}

impl Others {
    fn type_one(&mut self) -> char {
        self.n_typed += 1;
        char::from_u32(0x4e00 + self.n_typed).expect("few enough characters")
    }

    fn delete_all(&mut self, bytes: &[u8]) {
        self.deleted.extend(lossy(bytes).chars());
    }

    fn note(&mut self, kind: &str, detail: &str) {
        *self.seen.entry(kind.to_string()).or_default() += 1;
        self.log.push(format!("{kind} {detail}"));
    }

    fn is_in_a_save(&self) -> bool {
        self.jobs.values().any(Job::is_brief)
    }

    /// The next step of what goes on with this file, or the first one of `kind`.
    fn act(&mut self, root: &Path, path: &RelativePath, kind: Kind, at: usize) {
        let file = root.join("shared").join(path);
        if let Some(job) = self.jobs.remove(path) {
            self.go_on(&file, path, job, at);
            return;
        }
        self.note(&format!("{kind:?}"), &path.display().to_string());
        let other = root.join("other-program");
        fs::create_dir_all(file.parent().expect("has a parent")).expect("a directory");
        let old = fs::read(&file).ok();
        let bytes = old.clone().unwrap_or_default();
        let text = String::from_utf8(bytes.clone()).unwrap_or_default();
        if matches!(kind, Kind::RenameAside | Kind::Truncate) {
            // The clock of the file system ticks every 4 ms: no two saves in one tick.
            std::thread::sleep(Duration::from_millis(5));
        }
        match kind {
            Kind::InsertInPlace => {
                let new = insert(&text, self.type_one(), at);
                fs::write(&file, new).expect("write in place");
            }
            Kind::InsertByRename => {
                let new = insert(&text, self.type_one(), at);
                fs::write(&other, new).expect("write another file");
                fs::rename(&other, &file).expect("rename over");
            }
            Kind::DeleteOne => {
                let mut chars: Vec<char> = text.chars().collect();
                if !chars.is_empty() {
                    self.deleted.insert(chars.remove(at % chars.len()));
                    fs::write(&file, chars.into_iter().collect::<String>()).expect("written");
                }
            }
            Kind::DeleteFile => {
                self.delete_all(&bytes);
                let _ = fs::remove_file(&file);
            }
            Kind::MakeBinary => {
                self.delete_all(&bytes);
                fs::write(&file, [0xff, at as u8]).expect("write bytes");
            }
            Kind::RenameAside => {
                if old.is_some() {
                    fs::rename(&file, &other).expect("rename away");
                    let new = insert(&text, self.type_one(), at);
                    self.jobs.insert(path.clone(), Job::Create(new));
                }
            }
            Kind::Truncate => {
                if old.is_some() {
                    let handle = File::create(&file).expect("truncate");
                    let new = insert(&text, self.type_one(), at);
                    self.jobs.insert(path.clone(), Job::Fill(handle, new));
                }
            }
            Kind::Append => {
                if old.is_some() && String::from_utf8(bytes).is_ok() {
                    let handle = File::options().append(true).open(&file).expect("open");
                    self.jobs.insert(path.clone(), Job::Append(handle));
                }
            }
            Kind::DeleteStaged | Kind::RenumberStaged => {
                let base = root.join("shared");
                // Whoever has one of them open writes to a file without a name from now on.
                if self.is_in_a_save() || kind == Kind::RenumberStaged && self.daemon_runs {
                    return;
                }
                self.jobs.clear();
                for name in sandbox::staged_names(&base).unwrap_or_default() {
                    let staged = base.join(format!("{}/{name:016x}", sandbox::STAGED_DIR));
                    let bytes = fs::read(&staged).unwrap_or_default();
                    if kind == Kind::RenumberStaged {
                        fs::write(&other, bytes).expect("copy");
                        fs::rename(&other, &staged).expect("rename over");
                    } else if PATHS.iter().any(|path| {
                        // Not the only copy of anything.
                        fs::read(base.join(path)).is_ok_and(|text| {
                            lossy(&bytes).chars().all(|c| lossy(&text).contains(c))
                        })
                    }) {
                        fs::remove_file(&staged).expect("removed");
                    }
                }
            }
            Kind::SecondDaemon => {
                if Files::open(&root.join("shared"), Instant::now()).is_ok() {
                    self.note("a second daemon started", "");
                }
            }
        }
    }

    fn go_on(&mut self, file: &Path, path: &RelativePath, job: Job, at: usize) {
        self.note("next step", &path.display().to_string());
        match job {
            Job::Create(new) => fs::write(file, new).expect("create"),
            Job::Fill(mut handle, new) => handle.write_all(new.as_bytes()).expect("write"),
            Job::Append(mut handle) => {
                let token = self.type_one();
                write!(handle, "{token}").expect("append");
                if !at.is_multiple_of(5) {
                    self.jobs.insert(path.clone(), Job::Append(handle));
                }
            }
        }
    }
}

struct Daemon {
    doc: Document,
    files: Files,
    sync: SyncState,
}

struct World {
    rng: StdRng,
    /// The folder is one below: `root/shared`.
    root: PathBuf,
    others: Rc<RefCell<Others>>,
    kinds: Vec<(Kind, u32)>,
    daemon: Option<Daemon>,
    peer: Document,
    peer_sync: SyncState,
    /// Edits the editor has no answer for: number, file, character, place.
    unanswered: Vec<(u64, RelativePath, char, usize)>,
    n_edits: u64,
    git_runs: bool,
    joining: bool,
    now: Instant,
}

fn text_of(doc: &Document, path: &RelativePath) -> Option<String> {
    match doc.current_file_content(path) {
        Some(Content::String(text)) => Some(text.clone()),
        _ => None,
    }
}

impl World {
    fn new(root: &Path, seed: u64, kinds: Vec<(Kind, u32)>) -> Self {
        fs::create_dir(root.join("shared")).expect("make the shared folder");
        let mut world = Self {
            rng: StdRng::seed_from_u64(seed),
            root: root.to_path_buf(),
            others: Rc::default(),
            kinds,
            daemon: None,
            peer: Document::default(),
            peer_sync: SyncState::new(),
            unanswered: vec![],
            n_edits: 0,
            git_runs: false,
            joining: seed.is_multiple_of(3),
            now: Instant::now(),
        };
        for path in PATHS.map(RelativePath::new) {
            if world.joining {
                let text: String = std::iter::repeat_with(|| world.others.borrow_mut().type_one())
                    .take(3)
                    .collect();
                world.peer.update_text(&text, &path);
            }
            world
                .others
                .borrow_mut()
                .act(root, &path, Kind::InsertInPlace, 0);
        }
        world
    }

    fn dir(&self) -> PathBuf {
        self.root.join("shared")
    }

    fn note(&self, kind: &str, detail: &str) {
        self.others.borrow_mut().note(kind, detail);
    }

    fn path(&mut self) -> RelativePath {
        RelativePath::new(PATHS[self.rng.random_range(0..PATHS.len())])
    }

    fn kind(&mut self) -> Kind {
        let total: u32 = self.kinds.iter().map(|(_, weight)| weight).sum();
        let mut n = self.rng.random_range(0..total);
        for (kind, weight) in &self.kinds {
            if n < *weight {
                return *kind;
            }
            n -= weight;
        }
        unreachable!("the weights add up")
    }

    /// Something happens at one of the next accesses of the disk.
    fn arm(&mut self) {
        let most = [6, 15, 40][self.rng.random_range(0..3)];
        let after = self.rng.random_range(0..most);
        let (what, action) = match self.rng.random_range(0..10) {
            0 | 1 => ("arm crash", fault::Action::Crash),
            2 | 3 => ("arm failure", fault::Action::Fail),
            4 => ("arm failing look", fault::Action::FailLook),
            _ => {
                let (path, kind) = (self.path(), self.kind());
                let at = self.rng.random_range(0..100);
                let (others, root) = (Rc::clone(&self.others), self.root.clone());
                let action = Box::new(move || {
                    // Not while another program is what accesses the disk.
                    if let Ok(mut others) = others.try_borrow_mut() {
                        others.act(&root, &path, kind, at);
                    }
                });
                ("arm another program", fault::Action::Outside(action))
            }
        };
        self.note(what, &format!("after {after}"));
        fault::arm_at_any_point(&self.dir(), after, action);
    }

    /// The process is gone, and SQLite has no chance to tidy up: its files stay as they are.
    fn kill(&mut self) {
        let store = self.dir().join(sandbox::STORE_DIR);
        let kept: Vec<_> = ["store", "store-wal"]
            .map(|name| store.join(name))
            .into_iter()
            .filter_map(|file| Some((fs::read(&file).ok()?, file)))
            .collect();
        if self.daemon.take().is_some() {
            for name in ["store", "store-wal", "store-shm"] {
                let _ = fs::remove_file(store.join(name));
            }
            for (bytes, file) in kept {
                fs::write(file, bytes).expect("put the store back");
            }
            self.note("kill", "");
            self.others.borrow_mut().daemon_runs = false;
        }
        self.git_runs = false;
    }

    /// Whether the daemon runs afterwards.
    fn start(&mut self) -> bool {
        if self.daemon.is_some() {
            return true;
        }
        match Files::open(&self.dir(), self.now) {
            Ok((files, saved)) => {
                let mut doc = if saved.is_empty() {
                    Document::default()
                } else {
                    Document::try_load(&saved).expect("a saved document is readable")
                };
                doc.set_actor_from_hex("00112233445566778899aabbccddeeff");
                self.peer_sync = SyncState::new();
                self.daemon = Some(Daemon {
                    doc,
                    files,
                    sync: SyncState::new(),
                });
                self.note("start", "");
                self.others.borrow_mut().daemon_runs = true;
                true
            }
            Err(error) => {
                assert!(fault::fired(), "cannot start: {error:#}");
                false
            }
        }
    }

    /// As the daemon does for every cause. Whether all of it worked.
    fn reconcile(&mut self) -> bool {
        if self.git_runs || !self.start() {
            return false;
        }
        let Some(daemon) = &mut self.daemon else {
            return false;
        };
        let mut paths: HashSet<RelativePath> = daemon.files.known().cloned().collect();
        paths.extend(daemon.doc.files());
        paths.extend(PATHS.map(RelativePath::new));
        let dir = self.root.join("shared");
        let mut folders = vec![dir.clone()];
        while let Some(folder) = folders.pop() {
            for entry in fs::read_dir(folder).into_iter().flatten().flatten() {
                let path = entry.path();
                if path.ends_with(".teamtypev") {
                } else if path.is_dir() {
                    folders.push(path);
                } else {
                    paths.insert(RelativePath::try_from_path(&dir, &path).expect("below"));
                }
            }
        }
        let mut paths: Vec<_> = paths.into_iter().collect();
        if self.joining {
            paths.retain(|path| PATHS.contains(&&*path.display().to_string()));
        }
        paths.sort_by_key(|path| path.display().to_string());
        let before: Vec<_> = paths
            .iter()
            .filter(|path| text_of(&daemon.doc, path).is_some())
            .cloned()
            .collect();
        let result = reconcile(daemon, self.now, paths, self.joining);
        // Out of scope: Automerge drops what a peer typed at the same time into a text that is
        // removed as a whole. The daemon can only do that to text it has not received.
        let known: String = daemon
            .doc
            .files()
            .iter()
            .filter_map(|path| text_of(&daemon.doc, path))
            .collect();
        for path in before {
            if text_of(&daemon.doc, &path).is_none()
                && let Some(text) = text_of(&self.peer, &path)
            {
                let mut others = self.others.borrow_mut();
                for c in text.chars().filter(|c| !known.contains(*c)) {
                    if others.deleted.insert(c) {
                        others.note("typed into a text removed at the same time", "");
                    }
                }
            }
        }
        if let Err(error) = &result {
            self.others.borrow_mut().log.push(format!("  {error:#}"));
        }
        result.is_ok()
    }

    /// Whether the daemon and the peer know the same afterwards.
    fn sync(&mut self) -> bool {
        if !self.start() {
            return false;
        }
        let Some(daemon) = &mut self.daemon else {
            return false;
        };
        let before = PATHS.map(|path| text_of(&daemon.doc, &RelativePath::new(path)));
        loop {
            // Nothing leaves the daemon unsaved.
            if daemon.files.save(&mut daemon.doc).is_err() {
                return false;
            }
            let to_peer = daemon.doc.generate_sync_message(&mut daemon.sync);
            let to_daemon = self.peer.generate_sync_message(&mut self.peer_sync);
            if to_peer.is_none() && to_daemon.is_none() {
                // Out of scope, as in `reconcile`: typed here into a text the peer removed.
                for (path, text) in PATHS.iter().zip(before) {
                    if daemon
                        .doc
                        .current_file_content(&RelativePath::new(path))
                        .is_none()
                    {
                        self.others
                            .borrow_mut()
                            .delete_all(text.unwrap_or_default().as_bytes());
                    }
                }
                return true;
            }
            if let Some(message) = to_peer {
                self.peer
                    .try_receive_sync_message_log_patches(message, &mut self.peer_sync)
                    .expect("the peer takes the message");
            }
            if let Some(message) = to_daemon {
                daemon
                    .doc
                    .try_receive_sync_message_log_patches(message, &mut daemon.sync)
                    .expect("the daemon takes the message");
            }
        }
    }

    fn peer_edits(&mut self) {
        if !self.sync() {
            return;
        }
        let path = self.path();
        let Some(text) = text_of(&self.peer, &path) else {
            return;
        };
        let at = self.rng.random_range(0..100);
        let mut others = self.others.borrow_mut();
        let new = match self.rng.random_range(0..20) {
            0 => None,
            1 | 2 if !text.is_empty() => {
                let mut chars: Vec<char> = text.chars().collect();
                others.deleted.insert(chars.remove(at % chars.len()));
                Some(chars.into_iter().collect())
            }
            _ => Some(insert(&text, others.type_one(), at)),
        };
        if let Some(new) = &new {
            self.peer.update_text(new, &path);
        } else {
            others.delete_all(text.as_bytes());
            self.peer.remove_file(&path);
        }
        others.note("peer edits", &format!("{path}: {new:?}"));
        drop(others);
        self.sync();
    }

    fn editor_types(&mut self) {
        self.n_edits += 1;
        let token = self.others.borrow_mut().type_one();
        let edit = (
            self.n_edits,
            self.path(),
            token,
            self.rng.random_range(0..100),
        );
        self.note("editor types", &format!("{edit:?}"));
        self.unanswered.push(edit);
    }

    /// The editor sends all edits that were not answered; the daemon answers what is saved.
    fn send_edits(&mut self) {
        if !self.start() {
            return;
        }
        let Some(daemon) = &mut self.daemon else {
            return;
        };
        for (n, path, token, at) in &self.unanswered {
            if daemon.files.is_applied("editor", *n) {
                self.others.borrow_mut().note("edit sent again", "");
                continue;
            }
            match daemon.doc.current_file_content(path) {
                Some(Content::String(text)) => {
                    let text = insert(text, *token, *at);
                    daemon.doc.update_text(&text, path);
                }
                // An editor opens the file first; the daemon looks then, and may wait. Here it
                // does not type.
                _ => drop(self.others.borrow_mut().deleted.insert(*token)),
            }
            daemon.files.set_applied("editor", *n);
        }
        if daemon.files.save(&mut daemon.doc).is_ok() {
            self.unanswered.clear();
        }
    }

    /// Another program writes the very text that the document has, as Git does that takes a peer's
    /// commit; then the peer may type on before the daemon looks.
    fn outside_writes_shared_text(&mut self) {
        if self.git_runs
            || self.joining
            || !self.others.borrow().jobs.is_empty()
            || !self.is_quiet()
        {
            return;
        }
        self.peer_edits();
        for path in PATHS.map(RelativePath::new) {
            if let Some(daemon) = &self.daemon
                && let Some(shared) = text_of(&daemon.doc, &path)
            {
                self.note("outside", &format!("writes the shared text of {path}"));
                let file = self.dir().join(&path);
                fs::create_dir_all(file.parent().expect("has a parent")).expect("a directory");
                fs::write(file, shared).expect("write in place");
            }
        }
        assert!(self.is_quiet());
    }

    /// Lets the time pass that the daemon wants to wait; whether everything works then.
    fn is_quiet(&mut self) -> bool {
        (0..8).all(|_| {
            self.now += Duration::from_secs(3);
            self.reconcile()
        })
    }

    fn act(&mut self) {
        if self.joining && self.rng.random_range(0..10) == 0 && self.sync() && self.reconcile() {
            self.note("the join is complete", "");
            self.joining = false;
        }
        if self.rng.random_range(0..15) == 0 {
            self.outside_writes_shared_text();
        }
        if self.rng.random_range(0..2) == 0 {
            self.arm();
        }
        match self.rng.random_range(0..12) {
            0..=4 => {
                let (path, kind) = (self.path(), self.kind());
                let at = self.rng.random_range(0..100);
                self.others.borrow_mut().act(&self.root, &path, kind, at);
            }
            5..=7 => self.peer_edits(),
            8..=9 => {
                self.editor_types();
                self.send_edits();
            }
            10 if self.daemon.is_some() => {
                self.git_runs = !self.git_runs;
                self.note("Git starts or ends", &self.git_runs.to_string());
            }
            _ => {}
        }
        if self.rng.random_range(0..4) != 0 {
            self.reconcile();
        }
        if let Some(daemon) = &self.daemon {
            for path in PATHS.map(RelativePath::new) {
                self.others.borrow_mut().log.push(format!(
                    "    {path}: document {:?}, disk {:?}",
                    text_of(&daemon.doc, &path),
                    fs::read(self.root.join("shared").join(&path))
                        .map(|bytes| lossy(&bytes).into_owned())
                        .ok(),
                ));
            }
        }
        let dead = fault::fired_crash();
        if fault::disarm() {
            self.note("fault went off", "");
        }
        if dead || self.rng.random_range(0..12) == 0 {
            self.kill();
        }
        // A save takes other programs less time than the daemon waits.
        self.now += if self.others.borrow().is_in_a_save() {
            Duration::from_millis(10)
        } else {
            Duration::from_millis([10, 150, 1000, 200_000][self.rng.random_range(0..4)])
        };
        if self.others.borrow().is_in_a_save() && self.rng.random_range(0..4) == 0 {
            self.finish_saves();
        }
    }

    fn finish_saves(&self) {
        let mut others = self.others.borrow_mut();
        let paths: Vec<_> = others
            .jobs
            .iter()
            .filter(|(_, job)| job.is_brief())
            .map(|(path, _)| path.clone())
            .collect();
        for path in paths {
            others.act(&self.root, &path, Kind::InsertInPlace, 0);
        }
    }

    fn check(&mut self) {
        self.finish_saves();
        self.git_runs = false;
        self.kill();
        self.send_edits();
        assert!(self.sync());
        self.is_quiet();
        self.joining = false;
        assert!(self.is_quiet() && self.sync() && self.is_quiet() && self.sync());
        // Who appended writes a last time, then is gone; the daemon's own files go after a while.
        self.others.borrow_mut().jobs.clear();
        self.now += Duration::from_secs(1000);
        assert!(self.is_quiet());
        let daemon = self.daemon.as_mut().expect("runs");
        let heads = daemon.doc.get_heads();
        assert!(self.is_quiet() && self.sync());
        let daemon = self.daemon.as_mut().expect("runs");
        assert_eq!(heads, daemon.doc.get_heads(), "still changing");
        // The text of the files, and of the copies made where text could not be merged.
        let (mut all, mut copies) = (String::new(), vec![]);
        let dir = self.root.join("shared");
        let paths: HashSet<_> = PATHS
            .map(RelativePath::new)
            .into_iter()
            .chain(daemon.doc.files())
            .collect();
        for path in &paths {
            let shared = daemon.doc.current_file_content(path);
            assert_eq!(
                shared,
                self.peer.current_file_content(path),
                "{path}: the peer"
            );
            let shared = shared.map(|content| match content {
                Content::String(text) => {
                    if PATHS.contains(&&*path.display().to_string()) {
                        all += text;
                    } else {
                        copies.push(text);
                    }
                    text.as_bytes()
                }
                Content::Bytes(bytes) => bytes,
            });
            assert_eq!(
                shared,
                fs::read(dir.join(path)).ok().as_deref(),
                "{path}: the disk"
            );
        }
        let mut others = self.others.borrow_mut();
        if !copies.is_empty() {
            others.note("copy", "");
        }
        assert_eq!(
            sandbox::staged_names(&dir).expect("readable"),
            Vec::<u64>::new()
        );
        for token in (1..=others.n_typed).filter_map(|n| char::from_u32(0x4e00 + n)) {
            let n = all.matches(token).count();
            let in_copy = copies.iter().any(|copy| copy.contains(token));
            assert!(
                n == 1 || (n == 0 && (in_copy || others.deleted.contains(&token))),
                "{token} is there {n} times in {all:?}"
            );
        }
    }
}

#[test]
fn everything_typed_is_there_exactly_once() {
    let seeds = std::env::var("SIM_SEEDS").unwrap_or_else(|_| "0..150".into());
    let (from, to) = seeds.split_once("..").expect("from..to");
    let (from, to): (u64, u64) = (
        from.parse().expect("a number"),
        to.parse().expect("a number"),
    );
    let only = std::env::var("SIM_ONLY").ok();
    let mut kinds = KINDS.to_vec();
    if let Some(only) = &only {
        kinds.retain(|(kind, _)| format!("{kind:?}") == *only);
    }
    let count = std::env::var_os("SIM_COUNT").is_some();
    let (mut seen, mut n_failed): (BTreeMap<String, usize>, usize) = (BTreeMap::new(), 0);
    for seed in from..to {
        let root = tempfile::tempdir().expect("a temporary folder");
        let mut world = World::new(root.path(), seed, kinds.clone());
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            for _ in 0..40 {
                world.act();
            }
            world.check();
        }));
        fault::disarm();
        if let Err(panic) = run {
            if count {
                n_failed += 1;
                continue;
            }
            println!("seed {seed}:\n{}", world.others.borrow().log.join("\n"));
            std::panic::resume_unwind(panic);
        }
        for (kind, n) in &world.others.borrow().seen {
            *seen.entry(kind.clone()).or_default() += n;
        }
    }
    println!("{only:?}: {n_failed} of {} runs failed", to - from);
    assert_eq!(n_failed, 0);
    println!("{seen:#?}");
    for kind in ["kill", "fault went off", "edit sent again"] {
        assert!(seen.contains_key(kind), "{kind} never happened");
    }
}

fn reconcile(
    daemon: &mut Daemon,
    now: Instant,
    paths: Vec<RelativePath>,
    joining: bool,
) -> anyhow::Result<()> {
    daemon.files.reconcile(&mut daemon.doc, now, paths, joining)
}
