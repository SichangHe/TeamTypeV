// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! 🧑 "exploit the pure core for reproducibility e.g. simulation tests"
//!
//! Seeded simulation of `files.rs` with the real rules, store, document and folder: a daemon, a
//! peer, an editor that sends each edit again until it is answered, and another program, which acts
//! also between any two accesses of the disk. There, a write may also fail or the daemon be killed.
//!
//! The judge knows nothing of the rules. Everyone types characters that nobody typed before. In the
//! end each of them is there exactly once, unless someone deleted it.
//!
//! `SIM_SEEDS=from..to` runs other seeds; a failure names its seed.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use automerge::sync::State as SyncState;
use rand::{RngExt, SeedableRng, rngs::StdRng};

use crate::document::{Content, Document};
use crate::files::Files;
use crate::path::RelativePath;
use crate::sandbox::{self, fault};

const PATHS: [&str; 2] = ["a.txt", "sub/b.txt"];

/// What the judge knows: who typed what, and what someone deleted.
#[derive(Default)]
struct Ledger {
    n_typed: u32,
    deleted: HashSet<char>,
}

impl Ledger {
    fn type_one(&mut self) -> char {
        self.n_typed += 1;
        char::from_u32(0x4e00 + self.n_typed).expect("few enough characters")
    }

    fn delete_all(&mut self, bytes: &[u8]) {
        self.deleted.extend(String::from_utf8_lossy(bytes).chars());
    }
}

/// Another program. It reads the file right before it writes it.
#[derive(Clone, Copy, Debug)]
enum Outside {
    InsertInPlace,
    InsertByRename,
    DeleteOne,
    DeleteFile,
    MakeBinary,
}

fn insert(text: &str, token: char, at: usize) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    chars.insert(at % (chars.len() + 1), token);
    chars.into_iter().collect()
}

fn outside(ledger: &mut Ledger, dir: &Path, file: &Path, action: Outside, at: usize) {
    fs::create_dir_all(file.parent().expect("has a parent")).expect("make the directory");
    let old = fs::read(file).ok();
    let text = old.clone().and_then(|bytes| String::from_utf8(bytes).ok());
    match action {
        Outside::InsertInPlace => {
            let new = insert(&text.unwrap_or_default(), ledger.type_one(), at);
            fs::write(file, new).expect("write in place");
        }
        Outside::InsertByRename => {
            let new = insert(&text.unwrap_or_default(), ledger.type_one(), at);
            let other = dir.join("other-program");
            fs::write(&other, new).expect("write another file");
            fs::rename(&other, file).expect("rename over");
        }
        Outside::DeleteOne => {
            let mut chars: Vec<char> = text.unwrap_or_default().chars().collect();
            if !chars.is_empty() {
                ledger.deleted.insert(chars.remove(at % chars.len()));
                fs::write(file, chars.into_iter().collect::<String>()).expect("write in place");
            }
        }
        Outside::DeleteFile => {
            ledger.delete_all(&old.unwrap_or_default());
            let _ = fs::remove_file(file);
        }
        Outside::MakeBinary => {
            ledger.delete_all(&old.unwrap_or_default());
            fs::write(file, [0xff, at as u8]).expect("write bytes");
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
    ledger: Rc<RefCell<Ledger>>,
    daemon: Option<Daemon>,
    peer: Document,
    peer_sync: SyncState,
    /// Edits the editor has no answer for: number, file, character, place.
    unanswered: Vec<(u64, RelativePath, char, usize)>,
    n_edits: u64,
    git_runs: bool,
    log: Vec<String>,
    /// How often each kind of event happened, to see that the simulation reaches it.
    seen: BTreeMap<&'static str, usize>,
}

fn text_of(doc: &Document, path: &RelativePath) -> Option<String> {
    match doc.current_file_content(path) {
        Some(Content::String(text)) => Some(text.clone()),
        _ => None,
    }
}

impl World {
    fn new(root: &Path, seed: u64) -> Self {
        fs::create_dir(root.join("shared")).expect("make the shared folder");
        Self {
            rng: StdRng::seed_from_u64(seed),
            root: root.to_path_buf(),
            ledger: Rc::default(),
            daemon: None,
            peer: Document::default(),
            peer_sync: SyncState::new(),
            unanswered: vec![],
            n_edits: 0,
            git_runs: false,
            log: vec![],
            seen: BTreeMap::new(),
        }
    }

    fn dir(&self) -> PathBuf {
        self.root.join("shared")
    }

    fn note(&mut self, kind: &'static str, detail: &str) {
        *self.seen.entry(kind).or_default() += 1;
        self.log.push(format!("{kind} {detail}"));
    }

    fn path(&mut self) -> RelativePath {
        RelativePath::new(PATHS[self.rng.random_range(0..PATHS.len())])
    }

    fn outside_action(&mut self) -> Outside {
        match self.rng.random_range(0..18) {
            0..=7 => Outside::InsertInPlace,
            8..=13 => Outside::InsertByRename,
            14 | 15 => Outside::DeleteOne,
            16 => Outside::DeleteFile,
            _ => Outside::MakeBinary,
        }
    }

    /// Something happens at one of the next accesses of the disk.
    fn arm(&mut self) {
        let most = [6, 15, 40][self.rng.random_range(0..3)];
        let after = self.rng.random_range(0..most);
        let dir = self.dir();
        let action = match self.rng.random_range(0..10) {
            0..=2 => fault::Action::Crash,
            3 | 4 => fault::Action::Fail,
            5..=8 => {
                let (path, action) = (self.path(), self.outside_action());
                let at = self.rng.random_range(0..100);
                let ledger = Rc::clone(&self.ledger);
                let (root, file) = (self.root.clone(), dir.join(&path));
                self.note("arm outside", &format!("{action:?} {path} after {after}"));
                fault::arm_at_any_point(
                    &dir,
                    after,
                    fault::Action::Outside(Box::new(move || {
                        outside(&mut ledger.borrow_mut(), &root, &file, action, at);
                    })),
                );
                return;
            }
            _ => return self.arm_late_write(after),
        };
        let crash = matches!(action, fault::Action::Crash);
        self.note(
            if crash { "arm crash" } else { "arm failure" },
            &format!("after {after}"),
        );
        fault::arm_at_any_point(&dir, after, action);
    }

    /// Another program opens the file and reads it; it writes at the next access of the disk, maybe
    /// into the file that the daemon has just exchanged.
    fn arm_late_write(&mut self, after: usize) {
        let path = self.path();
        let (dir, file) = (self.dir(), self.dir().join(&path));
        let ledger = Rc::clone(&self.ledger);
        self.note("arm late write", &format!("{path} after {after}"));
        fault::arm_at_any_point(
            &self.dir(),
            after,
            fault::Action::Outside(Box::new(move || {
                use std::io::{Read, Seek, Write};
                let Ok(mut handle) = fs::File::options().read(true).write(true).open(&file) else {
                    return;
                };
                let mut old = String::new();
                if handle.read_to_string(&mut old).is_err() {
                    return;
                }
                fault::arm_at_any_point(
                    &dir,
                    0,
                    fault::Action::Outside(Box::new(move || {
                        let new = insert(&old, ledger.borrow_mut().type_one(), 0);
                        handle
                            .rewind()
                            .and_then(|()| handle.set_len(0))
                            .expect("truncate");
                        handle.write_all(new.as_bytes()).expect("write late");
                    })),
                );
            })),
        );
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
        }
        self.git_runs = false;
    }

    /// Whether the daemon runs afterwards.
    fn start(&mut self) -> bool {
        if self.daemon.is_some() {
            return true;
        }
        match Files::open(&self.dir()) {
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
        let mut paths: Vec<_> = paths.into_iter().collect();
        paths.sort_by_key(|path| path.display().to_string());
        let before: Vec<_> = paths
            .iter()
            .filter(|path| text_of(&daemon.doc, path).is_some())
            .cloned()
            .collect();
        let result = daemon.files.reconcile(&mut daemon.doc, paths, false);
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
                let mut ledger = self.ledger.borrow_mut();
                for c in text.chars().filter(|c| !known.contains(*c)) {
                    if ledger.deleted.insert(c) {
                        *self
                            .seen
                            .entry("typed into a text removed at the same time")
                            .or_default() += 1;
                    }
                }
            }
        }
        if let Err(error) = &result {
            self.log.push(format!("  {error:#}"));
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
                        self.ledger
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
        let mut ledger = self.ledger.borrow_mut();
        let new = match self.rng.random_range(0..10) {
            0 => None,
            1 if !text.is_empty() => {
                let mut chars: Vec<char> = text.chars().collect();
                ledger.deleted.insert(chars.remove(at % chars.len()));
                Some(chars.into_iter().collect())
            }
            _ => Some(insert(&text, ledger.type_one(), at)),
        };
        if let Some(new) = &new {
            self.peer.update_text(new, &path);
        } else {
            ledger.delete_all(text.as_bytes());
            self.peer.remove_file(&path);
        }
        drop(ledger);
        self.note("peer edits", &format!("{path}: {new:?}"));
        self.sync();
    }

    fn editor_types(&mut self) {
        self.n_edits += 1;
        let token = self.ledger.borrow_mut().type_one();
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
                *self.seen.entry("edit sent again").or_default() += 1;
                continue;
            }
            if matches!(
                daemon.doc.current_file_content(path),
                Some(Content::Bytes(_))
            ) {
                // An editor cannot type into it; the character was never in the file.
                self.ledger.borrow_mut().deleted.insert(*token);
            } else {
                let text = text_of(&daemon.doc, path).unwrap_or_default();
                daemon.doc.update_text(&insert(&text, *token, *at), path);
            }
            daemon.files.set_applied("editor", *n);
        }
        if daemon.files.save(&mut daemon.doc).is_ok() {
            self.unanswered.clear();
        }
    }

    /// Another program writes the very text that the document has, as Git does that takes a peer's
    /// commit. The daemon looks before the document changes again: otherwise it cannot tell that
    /// both are one change (`docs/file-store.md`).
    fn outside_writes_shared_text(&mut self) {
        if self.git_runs || !self.reconcile() {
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
        assert!(self.reconcile());
    }

    fn act(&mut self) {
        if self.rng.random_range(0..15) == 0 {
            self.outside_writes_shared_text();
        }
        if self.rng.random_range(0..3) == 0 {
            self.arm();
        }
        match self.rng.random_range(0..12) {
            0..=2 => {
                let (path, action) = (self.path(), self.outside_action());
                let at = self.rng.random_range(0..100);
                self.note("outside", &format!("{action:?} {path}"));
                outside(
                    &mut self.ledger.borrow_mut(),
                    &self.root,
                    &self.dir().join(&path),
                    action,
                    at,
                );
            }
            3..=5 => self.peer_edits(),
            6..=8 => {
                self.editor_types();
                self.send_edits();
            }
            9 if self.daemon.is_some() => {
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
                self.log.push(format!(
                    "    {path}: document {:?}, disk {:?}",
                    text_of(&daemon.doc, &path),
                    fs::read(self.root.join("shared").join(&path))
                        .map(|b| String::from_utf8_lossy(&b).into_owned())
                        .ok(),
                ));
            }
        }
        let dead = fault::fired_crash();
        if fault::disarm() {
            *self.seen.entry("fault went off").or_default() += 1;
        }
        if dead || self.rng.random_range(0..12) == 0 {
            self.kill();
        }
    }

    fn check(&mut self) {
        self.git_runs = false;
        self.kill();
        self.send_edits();
        assert!(self.reconcile() && self.sync() && self.reconcile() && self.sync());
        // Once more, to see that it is quiet.
        let daemon = self.daemon.as_mut().expect("runs");
        let heads = daemon.doc.get_heads();
        assert!(self.reconcile() && self.reconcile() && self.sync());
        let daemon = self.daemon.as_mut().expect("runs");
        assert_eq!(heads, daemon.doc.get_heads(), "still changing");
        // The text of the files, and of the copies made where text met bytes: a copy may repeat.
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
        assert_eq!(
            sandbox::staged_names(&dir).expect("readable"),
            Vec::<u64>::new()
        );
        let ledger = self.ledger.borrow();
        for token in (1..=ledger.n_typed).filter_map(|n| char::from_u32(0x4e00 + n)) {
            let n = all.matches(token).count();
            let in_copy = copies.iter().any(|copy| copy.contains(token));
            assert!(
                n == 1 || (n == 0 && (in_copy || ledger.deleted.contains(&token))),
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
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for seed in from..to {
        let root = tempfile::tempdir().expect("a temporary folder");
        let mut world = World::new(root.path(), seed);
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            for _ in 0..40 {
                world.act();
            }
            world.check();
        }));
        fault::disarm();
        if let Err(panic) = run {
            println!("seed {seed}:\n{}", world.log.join("\n"));
            std::panic::resume_unwind(panic);
        }
        for (kind, n) in world.seen {
            *seen.entry(kind).or_default() += n;
        }
    }
    println!("{seen:#?}");
    for kind in [
        "kill",
        "fault went off",
        "arm late write",
        "edit sent again",
    ] {
        assert!(seen.contains_key(kind), "{kind} never happened");
    }
}
