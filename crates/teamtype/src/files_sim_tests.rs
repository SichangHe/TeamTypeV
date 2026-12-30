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
//! The daemon is called as the real one will: for files that a watcher names, late, together, or
//! not at all until a rescan, and else only when `Files::wake_at` asks. Git, or a busy computer,
//! can keep it from being called for long. Errors can last, and end.
//!
//! The judge knows nothing of the rules
//! - everyone types characters that nobody typed before; in the end each of them is there exactly
//!   once, unless someone deleted it, on the disk and at the peer, without help from outside
//! - a save that takes less time than the daemon waits is never seen half done
//! - after every call, the next one is asked for later than now
//! - what the user changes after a power cut, before the daemon runs again, counts; what the power cut
//!   had taken from such a file is in a copy
//! - failing writes leave no more than 1 staged file for each shared one
//!
//! `SIM_SEEDS=from..to` runs other seeds, `SIM_ONLY` one kind of outside action (`Kind`),
//! `SIM_COUNT` counts what fails; a failure names its seed.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::{self, File};
use std::io::Write;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

use automerge::sync::State as SyncState;
use rand::{RngExt, SeedableRng, rngs::StdRng};

use crate::document::{Content, Document};
use crate::files::Files;
use crate::path::RelativePath;
use crate::sandbox::{self, fault};
use crate::store;
use crate::types::TextDelta;

const ACTOR: &str = "00112233445566778899aabbccddeeff";
const PATHS: [&str; 4] = ["a.txt", "sub/b.txt", "sub/c.txt", "d.txt"];

/// What other programs do to a file, or to the daemon's own files.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    // In one step:
    InsertInPlace,
    InsertByRename,
    DeleteOne,
    DeleteFile,
    MakeBinary,
    // In several steps, mostly within a moment:
    /// Renames the file away, creates it, writes it: Vim with a backup.
    RenameAside,
    /// Truncates the file, then writes it: shells, Neovim, VS Code.
    Truncate,
    /// Writes the file in 2 parts.
    Halves,
    // For as long as it likes:
    /// `program >> file`
    Append,
    /// The same for a program of another user: nobody can ask whether it has the file open.
    AppendUnseen,
    /// For a while the file is a link or a directory; then it is back, or gone.
    MakeLink,
    MakeDirectory,
    // Not to a shared file:
    DeleteStaged,
    /// A copy or a restore, while no daemon runs: other inode numbers.
    RenumberStaged,
    SecondDaemon,
}

const KINDS: [(Kind, u32); 15] = [
    (Kind::InsertInPlace, 6),
    (Kind::InsertByRename, 6),
    (Kind::DeleteOne, 2),
    (Kind::DeleteFile, 1),
    (Kind::MakeBinary, 1),
    (Kind::RenameAside, 6),
    (Kind::Truncate, 6),
    (Kind::Halves, 4),
    (Kind::Append, 4),
    (Kind::AppendUnseen, 4),
    (Kind::MakeLink, 1),
    (Kind::MakeDirectory, 1),
    (Kind::DeleteStaged, 1),
    (Kind::RenumberStaged, 3),
    (Kind::SecondDaemon, 1),
];

/// One action of another program, with its random choices.
#[derive(Clone, Debug)]
struct Action {
    path: RelativePath,
    kind: Kind,
    at: usize,
    /// How long until its next step.
    gap: Duration,
}

/// What a program does next.
enum Step {
    /// It renamed the file away; what it will write.
    Create(String),
    /// It truncated the file through this handle, and may have written a part; what it will write.
    Fill(File, String),
    /// How often it will write again, and whether nobody can ask if it has the file open.
    Append(File, u32, bool),
    /// A link or a directory took the place of the file with these bytes.
    Restore(Vec<u8>),
}

/// A program between two steps.
struct Job {
    step: Step,
    due: Instant,
    gap: Duration,
    /// The whole text it saves; while it does so in less time than the daemon waits, the document
    /// loses none of it.
    whole: String,
}

impl Job {
    /// Whether the program is in the middle of a save.
    const fn is_a_save(&self) -> bool {
        matches!(self.step, Step::Create(_) | Step::Fill(..))
    }
}

/// The other programs, and what the judge knows: who typed what, and what someone deleted.
struct Others {
    now: Instant,
    n_typed: u32,
    deleted: HashSet<char>,
    /// In a file that was missing for longer than the daemon waits: may be there twice.
    twice: HashSet<char>,
    jobs: HashMap<RelativePath, Job>,
    /// Files that a watcher would name.
    events: Vec<RelativePath>,
    daemon_runs: bool,
    /// No program can write there now.
    is_sub_closed: bool,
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

fn is_same_file(handle: &File, path: &Path) -> bool {
    let inode = |metadata: fs::Metadata| metadata.ino();
    handle.metadata().map(inode).ok() == fs::symlink_metadata(path).map(inode).ok()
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

    /// The program writes `new` over whatever is there, which it did not read: that goes.
    fn overwrite(&mut self, file: &Path, new: &str) {
        let old = fs::read(file).unwrap_or_default();
        let gone = lossy(&old)
            .chars()
            .filter(|c| !new.contains(*c))
            .collect::<Vec<_>>();
        self.deleted.extend(gone);
    }

    fn tell_open(&self) {
        let handles = self.jobs.values().filter_map(|job| match &job.step {
            Step::Append(handle, _, false) | Step::Fill(handle, _) => Some(handle),
            _ => None,
        });
        let inode = |handle: &File| handle.metadata().expect("open").ino();
        fault::tell_open(fault::Open::Inodes(handles.map(inode).collect()));
    }

    /// The next step of what goes on with this file, or the first one of a new action.
    fn act(
        &mut self,
        root: &Path,
        Action {
            path,
            kind,
            at,
            gap,
        }: Action,
    ) {
        let file = root.join("shared").join(&path);
        if self.is_sub_closed && path.display().to_string().starts_with("sub") {
            return;
        }
        if let Some(job) = self.jobs.remove(&path) {
            self.go_on(&file, &path, job, at, gap);
            return;
        }
        self.note(&format!("{kind:?}"), &format!("{path}, {gap:?}"));
        let other = root.join("other-program");
        fs::create_dir_all(file.parent().expect("has a parent")).expect("a directory");
        let old = fs::read(&file).ok();
        let bytes = old.clone().unwrap_or_default();
        let text = String::from_utf8(bytes.clone()).unwrap_or_default();
        if matches!(kind, Kind::RenameAside | Kind::Truncate | Kind::Halves) {
            // The clock of the file system ticks every 4 ms: no two saves in one tick.
            std::thread::sleep(Duration::from_millis(5));
        }
        let mut job = |step, gap, whole: &str| {
            let job = Job {
                step,
                due: self.now + gap,
                gap,
                whole: whole.to_string(),
            };
            self.jobs.insert(path.clone(), job);
        };
        // Half a text lasts for less time than a missing one before it counts.
        let brief = if gap > Duration::from_secs(2) {
            gap
        } else {
            gap / 10
        };
        let wait = if gap > Duration::from_secs(2) {
            gap * 4
        } else {
            gap
        };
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
            Kind::RenameAside if old.is_some() => {
                fs::rename(&file, &other).expect("rename away");
                let new = insert(
                    &text,
                    char::from_u32(0x4e01 + self.n_typed).expect("one"),
                    at,
                );
                job(Step::Create(new.clone()), gap, &new);
                self.type_one();
            }
            Kind::Truncate if old.is_some() => {
                let handle = File::create(&file).expect("truncate");
                let new = insert(
                    &text,
                    char::from_u32(0x4e01 + self.n_typed).expect("one"),
                    at,
                );
                job(Step::Fill(handle, new.clone()), gap, &new);
                self.type_one();
            }
            Kind::Halves if old.is_some() => {
                let new = insert(
                    &text,
                    char::from_u32(0x4e01 + self.n_typed).expect("one"),
                    at,
                );
                let half = new.chars().count().div_ceil(2);
                let mut handle = File::create(&file).expect("truncate");
                let first: String = new.chars().take(half).collect();
                handle.write_all(first.as_bytes()).expect("written");
                let rest = new.chars().skip(half).collect();
                job(Step::Fill(handle, rest), brief, &new);
                self.type_one();
            }
            Kind::Append | Kind::AppendUnseen => {
                if old.is_some() && String::from_utf8(bytes).is_ok() {
                    let handle = File::options().append(true).open(&file).expect("open");
                    let is_unseen = kind == Kind::AppendUnseen;
                    let wait = if is_unseen {
                        wait.min(Duration::from_secs(5))
                    } else {
                        wait
                    };
                    job(Step::Append(handle, 2, is_unseen), wait, "");
                }
                self.tell_open();
            }
            Kind::MakeLink | Kind::MakeDirectory if old.is_some() => {
                fs::remove_file(&file).expect("removed");
                if kind == Kind::MakeLink {
                    std::os::unix::fs::symlink("nowhere", &file).expect("linked");
                } else {
                    fs::create_dir(&file).expect("made");
                }
                job(Step::Restore(bytes), wait, "");
            }
            Kind::RenameAside
            | Kind::Truncate
            | Kind::Halves
            | Kind::MakeLink
            | Kind::MakeDirectory => {}
            Kind::DeleteStaged | Kind::RenumberStaged => {
                let base = root.join("shared");
                // Whoever has one of them open writes to a file without a name from now on.
                if self.jobs.values().any(Job::is_a_save)
                    || kind == Kind::RenumberStaged && self.daemon_runs
                {
                    return;
                }
                self.jobs
                    .retain(|_, job| matches!(job.step, Step::Restore(_)));
                for name in sandbox::staged_names(&base).unwrap_or_default() {
                    let staged = base.join(format!("{}/{name:016x}", sandbox::STAGED_DIR));
                    let bytes = fs::read(&staged).unwrap_or_default();
                    if kind == Kind::RenumberStaged {
                        fs::write(&other, bytes).expect("copy");
                        let _ = fs::rename(&other, &staged);
                    } else if PATHS.iter().any(|path| {
                        // Not the only copy of anything.
                        fs::read(base.join(path)).is_ok_and(|text| {
                            lossy(&bytes)
                                .chars()
                                .all(|c| lossy(&text).contains(c) || self.deleted.contains(&c))
                        })
                    }) {
                        let _ = fs::remove_file(&staged);
                    }
                }
                return;
            }
            Kind::SecondDaemon => {
                let lock = root.join("shared").join(sandbox::STORE_DIR).join("lock");
                if self.daemon_runs && lock.exists() {
                    Files::open(&root.join("shared"), Instant::now(), ACTOR, None)
                        .expect_err("there is one already");
                }
                return;
            }
        }
        self.events.push(path);
    }

    fn go_on(&mut self, file: &Path, path: &RelativePath, job: Job, at: usize, gap: Duration) {
        self.log.push(format!("goes on with {path}"));
        // Longer than an empty or missing file waits.
        if job.is_a_save() && job.gap > Duration::from_secs(2) {
            self.note("a save outlasts the waits", "");
            self.twice.extend(job.whole.chars());
            if matches!(job.step, Step::Create(_)) {
                self.overwrite(file, &job.whole);
            }
        }
        if matches!(job.step, Step::Create(_)) && job.gap > Duration::from_millis(150) {
            // The daemon never saw this file, and a peer has another one with its name: that one
            // came here in the meantime.
            let there = fs::read(file).unwrap_or_default();
            if !lossy(&there).chars().any(|c| job.whole.contains(c)) {
                self.overwrite(file, &job.whole);
            }
        }
        match job.step {
            Step::Create(new) => fs::write(file, new).expect("create"),
            Step::Fill(mut handle, new) => {
                handle.write_all(new.as_bytes()).expect("write");
                if !is_same_file(&handle, file) {
                    return;
                }
            }
            Step::Append(mut handle, n, is_unseen) => {
                let token = self.type_one();
                write!(handle, "{token}").expect("append");
                let is_seen = is_same_file(&handle, file);
                if n > 0 && !at.is_multiple_of(5) {
                    let job = Job {
                        step: Step::Append(handle, n - 1, is_unseen),
                        // Within the time that the daemon watches a file that was just written.
                        due: self.now
                            + if is_unseen {
                                gap.min(Duration::from_secs(5))
                            } else {
                                gap * 4
                            },
                        ..job
                    };
                    self.jobs.insert(path.clone(), job);
                }
                if !is_seen {
                    // Nobody watches the daemon's own files.
                    return;
                }
            }
            Step::Restore(bytes) => {
                // The daemon may have put the file there itself: whoever put the other thing there
                // does not care.
                let is_strange = fs::symlink_metadata(file).is_ok_and(|it| !it.is_file());
                if is_strange && fs::remove_file(file).is_err() {
                    fs::remove_dir(file).expect("removed");
                }
                if at.is_multiple_of(2) {
                    let text = lossy(&bytes).into_owned();
                    self.overwrite(file, &text);
                    fs::write(file, bytes).expect("restored");
                } else if is_strange {
                    self.delete_all(&bytes);
                } else {
                    // Nor does anyone put back what was there; a joining daemon never saw it.
                    self.delete_all(&bytes);
                    return;
                }
            }
        }
        self.events.push(path.clone());
    }
}

/// A lasting error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Trouble {
    /// `sub` cannot be changed, or not even read.
    Sub(u32),
    /// Nothing can be staged.
    Staged,
    /// The lock is gone, so nothing can be saved.
    Lock,
}

impl Trouble {
    fn set(self, root: &Path, is_there: bool) {
        let dir = root.join("shared");
        let mode = |dir: PathBuf, mode| {
            fs::set_permissions(dir, fs::Permissions::from_mode(mode)).expect("set");
        };
        match self {
            Self::Sub(closed) => {
                fs::create_dir_all(dir.join("sub")).expect("made");
                mode(dir.join("sub"), if is_there { closed } else { 0o755 });
            }
            Self::Staged => {
                mode(
                    dir.join(sandbox::STAGED_DIR),
                    if is_there { 0o555 } else { 0o755 },
                );
            }
            Self::Lock => {
                let (lock, away) = (dir.join(sandbox::STORE_DIR).join("lock"), root.join("lock"));
                let _ = if is_there {
                    fs::rename(lock, away)
                } else {
                    fs::rename(away, lock)
                };
            }
        }
    }
}

struct Daemon {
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
    is_busy: bool,
    joining: bool,
    trouble: Option<Trouble>,
    /// How many staged files there may be while there is trouble.
    n_staged_allowed: usize,
    /// What the watcher will tell, and when.
    events: Vec<(Instant, RelativePath)>,
    /// When all files are looked at: after a start, Git, or lost events.
    rescan_at: Option<Instant>,
    /// What a power cut may bring back at each name in the folder: first what was there when it last
    /// went to the disk itself, if it did, then all since.
    history: BTreeMap<PathBuf, History>,
    n_looks: u32,
    changes: UsersChanges,
    begun: Instant,
    now: Instant,
}

#[derive(Default)]
struct History {
    is_first_synced: bool,
    /// Each with the number of the look that found it.
    contents: Vec<(u32, Option<Vec<u8>>)>,
}

/// What the power cut leaves of the files.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Cut {
    /// The computer was turned off in order.
    Nothing,
    /// All names are as they were at one moment, but the bytes may be missing: journals.
    OneMoment(u32),
    /// Each name for itself.
    Any,
}

fn text_of(doc: &Document, path: &RelativePath) -> Option<String> {
    match doc.current_file_content(path) {
        Some(Content::String(text)) => Some(text.clone()),
        _ => None,
    }
}

fn texts(doc: &Document) -> Vec<(RelativePath, String)> {
    let files = doc.files().into_iter();
    files
        .filter_map(|path| Some((path.clone(), text_of(doc, &path)?)))
        .collect()
}

/// Since the computer was started, while no daemon ran.
#[derive(Default)]
struct UsersChanges {
    /// What the document had.
    shared: HashMap<String, String>,
    is_cut: bool,
    typed: Vec<char>,
    /// Characters that the user saw and took away, with the text that they left.
    gone: Vec<(char, String)>,
    /// Characters that the power cut took away, before the user saved the file.
    torn: Vec<char>,
    /// Files that were on the disk, and that the user deleted.
    removed: Vec<RelativePath>,
}

impl World {
    fn new(root: &Path, seed: u64, kinds: Vec<(Kind, u32)>) -> Self {
        fs::create_dir(root.join("shared")).expect("make the shared folder");
        let now = Instant::now();
        let mut world = Self {
            rng: StdRng::seed_from_u64(seed),
            root: root.to_path_buf(),
            others: Rc::new(RefCell::new(Others {
                now,
                n_typed: 0,
                deleted: HashSet::new(),
                twice: HashSet::new(),
                jobs: HashMap::new(),
                events: vec![],
                daemon_runs: false,
                is_sub_closed: false,
                log: vec![],
                seen: BTreeMap::new(),
            })),
            kinds,
            daemon: None,
            peer: Document::default(),
            peer_sync: SyncState::new(),
            unanswered: vec![],
            n_edits: 0,
            git_runs: false,
            is_busy: false,
            joining: seed.is_multiple_of(3),
            trouble: None,
            n_staged_allowed: 0,
            events: vec![],
            rescan_at: Some(now),
            history: BTreeMap::new(),
            n_looks: 0,
            changes: UsersChanges::default(),
            begun: now,
            now,
        };
        for path in PATHS.map(RelativePath::new) {
            if world.joining {
                let text: String = std::iter::repeat_with(|| world.others.borrow_mut().type_one())
                    .take(3)
                    .collect();
                world.peer.update_text(&text, &path);
            }
            let first = Action {
                path,
                kind: Kind::InsertInPlace,
                at: 0,
                gap: Duration::ZERO,
            };
            world.others.borrow_mut().act(root, first);
        }
        world
    }

    fn files(&mut self) -> &mut Files {
        &mut self.daemon.as_mut().expect("runs").files
    }

    fn dir(&self) -> PathBuf {
        self.root.join("shared")
    }

    fn note(&self, kind: &str, detail: &str) {
        self.others.borrow_mut().note(kind, detail);
    }

    fn path(&mut self) -> RelativePath {
        // Mostly the same ones, so that things meet.
        RelativePath::new(PATHS[[0, 0, 0, 1, 1, 1, 2, 3][self.rng.random_range(0..8)]])
    }

    fn action(&mut self) -> Action {
        let total: u32 = self.kinds.iter().map(|(_, weight)| weight).sum();
        let mut n = self.rng.random_range(0..total);
        let kind = self.kinds.iter().find(|(_, weight)| {
            let is_it = n < *weight;
            n = n.saturating_sub(*weight);
            is_it
        });
        let kind = kind.expect("the weights add up").0;
        let ms = match self.rng.random_range(0..10) {
            0..=5 => self.rng.random_range(0..20),
            6..=8 => self.rng.random_range(20..1500),
            _ => self.rng.random_range(2500..8000),
        };
        Action {
            path: self.path(),
            kind,
            at: self.rng.random_range(0..100),
            gap: Duration::from_millis(ms),
        }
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
                let action = self.action();
                let (others, root) = (Rc::clone(&self.others), self.root.clone());
                let action = Box::new(move || {
                    // Not while another program is what accesses the disk.
                    if let Ok(mut others) = others.try_borrow_mut() {
                        others.act(&root, action);
                    }
                });
                ("arm another program", fault::Action::Outside(action))
            }
        };
        self.note(what, &format!("after {after}"));
        fault::arm_at_any_point(&self.dir(), after, action);
    }

    /// Whether the armed fault went off, and killed the daemon.
    fn after_fault(&mut self) {
        let dead = fault::fired_crash();
        if fault::fired() {
            fault::disarm();
            self.note("fault went off", "");
        }
        if dead {
            self.kill();
        }
    }

    /// The process is gone, and SQLite has no chance to tidy up: its files stay as they are.
    fn kill(&mut self) {
        self.end_trouble();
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
        // News of before may still come to the next one.
        let later = Duration::from_millis(self.rng.random_range(0..5000));
        self.rescan_at = Some(self.now + later);
    }

    fn remember_contents(&mut self) {
        self.n_looks += 1;
        for (path, content) in fault::take_synced() {
            let history = self.history.entry(path).or_default();
            history.is_first_synced = true;
            history.contents = vec![(self.n_looks, content)];
        }
        let staged = sandbox::staged_names(&self.dir()).unwrap_or_default();
        let staged = staged.into_iter().map(sandbox::staged_name);
        let staged = staged.map(|name| Path::new(sandbox::STAGED_DIR).join(name));
        let mut names: HashSet<PathBuf> = self.history.keys().cloned().collect();
        names.extend(PATHS.map(PathBuf::from));
        names.extend(staged);
        if self.others.borrow().is_sub_closed {
            names.retain(|name| !name.starts_with("sub"));
        }
        for name in names {
            let content = fs::read(self.dir().join(&name)).ok();
            let contents = &mut self.history.entry(name).or_default().contents;
            if contents.last().map(|(_, last)| last) != Some(&content) {
                contents.push((self.n_looks, content));
            }
        }
    }

    /// The power fails while the daemon writes: of the files nothing is sure but what was synced, each
    /// name for itself; the store is as it was saved last.
    fn power_cut(&mut self) {
        let is_restless = |world: &Self| {
            let files = world.daemon.as_ref().map(|daemon| &daemon.files);
            files.is_none_or(Files::is_waiting)
                || world.git_runs
                || world.joining
                || world.trouble.is_some()
                || world.rescan_at.is_some()
                || !world.events.is_empty()
                || !world.others.borrow().jobs.is_empty()
                || !world.others.borrow().events.is_empty()
        };
        // Such as after an event got lost, or while it tries again what failed.
        let has_unseen = |world: &Self| {
            let doc = world.daemon.as_ref().map(|daemon| daemon.files.doc());
            PATHS.map(RelativePath::new).iter().any(|path| {
                let shared = doc.and_then(|doc| doc.current_file_content(path));
                let shared = shared.map(|content| match content {
                    Content::String(text) => text.as_bytes(),
                    Content::Bytes(bytes) => bytes,
                });
                shared != fs::read(world.dir().join(path)).ok().as_deref()
            })
        };
        // What the daemon has not seen of others' changes is theirs to save.
        fault::disarm();
        self.pass(Duration::from_secs(3));
        if is_restless(self) {
            return;
        }
        // Now also what the last of them wrote is seen.
        self.pass(Duration::from_secs(3));
        if is_restless(self) || has_unseen(self) {
            return;
        }
        for _ in 0..self.rng.random_range(1..4) {
            self.editor_types();
            self.send_edits();
            if self.rng.random_range(0..2) == 0 {
                let after = self.rng.random_range(0..12);
                fault::arm_at_any_point(&self.dir(), after, fault::Action::Crash);
            }
            self.reconcile();
            if self.daemon.is_none() {
                break;
            }
        }
        fault::disarm();
        self.remember_contents();
        self.kill();
        let (_, saved) = store::Store::open(&self.dir()).expect("readable");
        let doc = Document::try_load(&saved.changes).unwrap_or_default();
        self.changes.shared = (texts(&doc).into_iter())
            .map(|(path, text)| (path.display().to_string(), text))
            .collect();
        let cut = match self.rng.random_range(0..4) {
            0 => Cut::Nothing,
            1 | 2 => {
                let moments = self.history.values().flat_map(|history| &history.contents);
                let moments: BTreeSet<u32> = moments.map(|(at, _)| *at).collect();
                let back = self.rng.random_range(0..moments.len().min(4));
                Cut::OneMoment(moments.into_iter().rev().nth(back).expect("in range"))
            }
            _ => Cut::Any,
        };
        for (name, history) in std::mem::take(&mut self.history) {
            let n = history.contents.len();
            let which = match (cut, self.rng.random_range(0..3)) {
                (Cut::Nothing, _) | (Cut::Any, 0) => n - 1,
                (Cut::OneMoment(moment), _) => {
                    let until = history.contents.partition_point(|(at, _)| *at <= moment);
                    until.saturating_sub(1)
                }
                (Cut::Any, 1) => n.saturating_sub(2),
                _ => self.rng.random_range(0..n),
            };
            let (since, mut content) = history.contents[which].clone();
            if cut == Cut::Any && content.is_none() {
                // Nothing else can be there of what came later.
                content.clone_from(&history.contents[n - 1].1);
            }
            if let Cut::OneMoment(moment) = cut
                && since > moment
                && !history.is_first_synced
            {
                content = None;
            }
            if cut != Cut::Nothing
                && (which > 0 || !history.is_first_synced)
                && let Some(bytes) = &mut content
            {
                let at = self.rng.random_range(0..=bytes.len());
                match self.rng.random_range(0..5) {
                    0 => bytes.clear(),
                    1 => bytes.truncate(at),
                    2 => bytes[at..].fill(0),
                    _ => {}
                }
            }
            let file = self.dir().join(&name);
            match content {
                Some(bytes) => {
                    fs::create_dir_all(file.parent().expect("has a parent")).expect("a directory");
                    let new = self.root.join("other-program");
                    fs::write(&new, bytes).expect("written");
                    fs::rename(new, file).expect("renamed");
                }
                None => {
                    let _ = fs::remove_file(file);
                }
            }
        }
        self.note("power cut", "");
        // What the computer finds is on the disk itself.
        self.remember_contents();
        for history in self.history.values_mut() {
            history.is_first_synced = true;
        }
        store::boot_again();
        self.is_busy = false;
        if cut != Cut::Any {
            self.user_changes(cut);
        }
        self.rescan_at = Some(self.now);
        self.reconcile();
        // Files that are missing or empty wait, too.
        self.pass(Duration::from_secs(5));
        self.check_users_changes();
    }

    /// Since the computer was started, and before the daemon is, the user works with the files.
    fn user_changes(&mut self, cut: Cut) {
        self.changes.is_cut = cut != Cut::Nothing;
        for path in PATHS {
            let file = self.dir().join(path);
            let Ok(old) = fs::read_to_string(&file) else {
                continue;
            };
            let what = self.rng.random_range(0..12);
            let mut others = self.others.borrow_mut();
            let mut chars: Vec<char> = old.chars().collect();
            let at = self.rng.random_range(0..=chars.len());
            // They do not see what is missing, and save that. The file can also be older than all that the
            // daemon still knows.
            let shared = self.changes.shared.get(path).cloned().unwrap_or_default();
            let unseen: Vec<char> = shared.chars().filter(|c| !chars.contains(c)).collect();
            let is_zeroed = chars.contains(&'\0');
            let mut token = |others: &mut Others| {
                let token = others.type_one();
                if is_zeroed {
                    // Such a file is not merged.
                    others.deleted.insert(token);
                    self.changes.torn.push(token);
                } else {
                    self.changes.typed.push(token);
                }
                token
            };
            let gone: Vec<char> = match what {
                0 | 1 => {
                    chars.push(token(&mut others));
                    vec![]
                }
                2 | 3 => {
                    chars.insert(at, token(&mut others));
                    vec![]
                }
                4 => chars.drain(at..).collect(),
                5 => std::mem::take(&mut chars),
                6 => chars.drain(at.saturating_sub(1)..at).collect(),
                7 => {
                    fs::remove_file(&file).expect("removed");
                    others.deleted.extend(chars);
                    others.deleted.extend(&unseen);
                    self.changes.torn.extend(unseen);
                    // Whether it was on the disk before is not always known.
                    if cut == Cut::Nothing {
                        self.changes.removed.push(RelativePath::new(path));
                    }
                    others.note("the user deletes a file", path);
                    continue;
                }
                8 => {
                    // Not by the user: a power cut may have torn it.
                    let permissions = fs::Permissions::from_mode(0o600);
                    fs::set_permissions(&file, permissions).expect("set");
                    continue;
                }
                _ => continue,
            };
            let is_changed = !gone.is_empty() || what < 4;
            if !is_changed {
                continue;
            }
            let new = chars.iter().collect::<String>();
            others.note(
                "the user changes a file",
                &format!("{path}: {old:?} to {new:?}, shared {shared:?}"),
            );
            if cut != Cut::Nothing {
                others.deleted.extend(&unseen);
                self.changes.torn.extend(unseen);
            }
            if !is_zeroed {
                // Some can be there twice.
                let gone = gone.iter().filter(|c| !new.contains(**c));
                (self.changes.gone).extend(gone.map(|c| (*c, new.clone())));
            }
            others.deleted.extend(gone);
            if what % 2 == 0 {
                fs::write(&file, new).expect("written");
            } else {
                let other = self.root.join("other-program");
                fs::write(&other, new).expect("written");
                fs::rename(other, &file).expect("renamed");
            }
        }
    }

    /// The document has what the user changed while no daemon ran, or a copy has what is gone.
    fn check_users_changes(&mut self) {
        let changes = std::mem::take(&mut self.changes);
        let doc = self.daemon.as_ref().expect("runs").files.doc();
        let all: String = texts(doc).into_iter().map(|(_, text)| text).collect();
        // Without the conflict copies.
        let in_files: String = (texts(doc).into_iter())
            .filter(|(path, _)| PATHS.contains(&&*path.display().to_string()))
            .map(|(_, text)| text)
            .collect();
        let lost: Vec<String> = (fs::read_dir(self.dir().join(".teamtypev")).expect("readable"))
            .map(|entry| entry.expect("readable"))
            .filter(|entry| lossy(entry.file_name().as_encoded_bytes()).starts_with("lost-"))
            .filter_map(|entry| Some(lossy(&fs::read(entry.path()).ok()?).into_owned()))
            .collect();
        for c in changes.typed {
            // A copy is enough for what they typed into a torn file.
            let in_copy = changes.is_cut && lost.iter().any(|lost| lost.contains(c));
            assert!(
                all.contains(c) || in_copy,
                "the user's {c} is not in {all:?}"
            );
            if in_copy {
                self.others.borrow_mut().deleted.insert(c);
            }
        }
        for (c, new) in changes.gone {
            // It can be an older content, which the power cut may have brought back. Of no text there is no
            // copy.
            assert!(
                !in_files.contains(c) || lost.contains(&new) || changes.is_cut && new.is_empty(),
                "the user's change is undone: {c} is in {in_files:?}"
            );
        }
        for c in changes.torn {
            assert!(
                all.contains(c) || lost.iter().any(|lost| lost.contains(c)),
                "{c} is gone, without a copy"
            );
        }
        for path in changes.removed {
            let is_there = doc.file_exists(&path);
            let what = if is_there { "undone" } else { "done" };
            self.note(&format!("the deletion is {what}"), &path.to_string());
        }
    }

    /// Whether the daemon runs afterwards.
    fn start(&mut self) -> bool {
        if self.daemon.is_some() {
            return true;
        }
        match Files::open(&self.dir(), self.now, ACTOR, None) {
            Ok(files) => {
                self.peer_sync = SyncState::new();
                self.daemon = Some(Daemon {
                    files,
                    sync: SyncState::new(),
                });
                self.rescan_at = Some(self.now);
                self.note("start", "");
                self.others.borrow_mut().daemon_runs = true;
                true
            }
            Err(error) => {
                assert!(fault::fired(), "cannot start: {error:#}");
                self.after_fault();
                false
            }
        }
    }

    /// All files on the disk, and whether every folder could be read.
    fn listing(&self) -> (HashSet<RelativePath>, bool) {
        let dir = self.dir();
        let (mut folders, mut paths) = (vec![dir.clone()], HashSet::new());
        let mut is_whole = true;
        while let Some(folder) = folders.pop() {
            let entries = fs::read_dir(folder);
            is_whole &= entries.is_ok();
            for entry in entries.into_iter().flatten().flatten() {
                let path = entry.path();
                if path.ends_with(".teamtypev") {
                } else if path.is_dir() {
                    folders.push(path);
                } else {
                    paths.insert(RelativePath::try_from_path(&dir, &path).expect("below"));
                }
            }
        }
        if self.joining {
            paths.retain(|path| PATHS.contains(&&*path.display().to_string()));
        }
        (paths, is_whole)
    }

    /// Calls `reconcile` for the files that the watcher named by now, and judges what it did.
    fn reconcile(&mut self) {
        if !self.start() {
            return;
        }
        let is_rescan = self.rescan_at.is_some_and(|at| at <= self.now);
        let mut paths = if is_rescan {
            let (paths, is_whole) = self.listing();
            self.rescan_at = (!is_whole).then(|| self.now + Duration::from_secs(60));
            paths
        } else {
            HashSet::new()
        };
        let now = self.now;
        paths.extend(
            self.events
                .extract_if(.., |(at, _)| *at <= now)
                .map(|(_, path)| path),
        );
        let mut paths: Vec<_> = paths.into_iter().collect();
        paths.sort_by_key(|path| path.display().to_string());
        let inodes = |dir: &Path| {
            PATHS.map(|path| fs::symlink_metadata(dir.join(path)).map(|it| it.ino()).ok())
        };
        let dir = self.dir();
        let inodes_before = inodes(&dir);
        let Some(daemon) = &mut self.daemon else {
            return;
        };
        let before = texts(daemon.files.doc());
        self.others.borrow().tell_open();
        if is_rescan {
            daemon.files.look_at_all();
        }
        let result = daemon.files.reconcile(now, paths, self.joining);
        let ms = now.duration_since(self.begun).as_millis();
        self.others
            .borrow_mut()
            .log
            .push(format!("  {ms} ms: a call"));
        let after = texts(daemon.files.doc());
        let known: String = after.iter().map(|(_, text)| text.as_str()).collect();
        let mut others = self.others.borrow_mut();
        for (path, before) in before {
            if let Some(job) = others.jobs.get(&path)
                && job.is_a_save()
                && (job.gap < Duration::from_millis(150)
                    || job.gap < Duration::from_millis(1500)
                        && fs::read(dir.join(&path)).unwrap_or_default().is_empty())
            {
                let lost = job.whole.chars().find(|c| {
                    before.contains(*c) && !known.contains(*c) && !others.deleted.contains(c)
                });
                assert!(lost.is_none(), "half a save counted: {lost:?} of {path}");
            }
            // Out of scope: Automerge drops what a peer typed at the same time into a text that is
            // removed as a whole. The daemon can only do that to text it has not received.
            if text_of(daemon.files.doc(), &path).is_none()
                && let Some(text) = text_of(&self.peer, &path)
            {
                for c in text.chars().filter(|c| !known.contains(*c)) {
                    if others.deleted.insert(c) {
                        others.note("typed into a text removed at the same time", "");
                    }
                }
            }
        }
        if let Err(error) = &result {
            others.log.push(format!("  {error:#}"));
        }
        drop(others);
        self.remember_contents();
        if fault::fired_crash() {
            self.after_fault();
            return;
        }
        self.after_fault();
        let Some(daemon) = &self.daemon else {
            return;
        };
        let wake_at = daemon.files.wake_at();
        assert!(
            wake_at.is_none_or(|at| at > now),
            "asks to be called again at once"
        );
        if self.trouble.is_some() {
            let moved = inodes(&dir)
                .into_iter()
                .zip(inodes_before)
                .filter(|(a, b)| a != b);
            self.n_staged_allowed += moved.count();
            let n_staged = sandbox::staged_names(&dir).map_or(0, |names| names.len());
            assert!(n_staged <= self.n_staged_allowed, "staged files pile up");
        }
    }

    /// Lets time pass. Everyone acts when it is time.
    fn pass(&mut self, time: Duration) {
        let end = self.now + time;
        loop {
            let named = std::mem::take(&mut self.others.borrow_mut().events);
            for path in named {
                // Late, or lost, which the system tells later.
                let later =
                    Duration::from_millis([0, 5, 100, 1000, 6000][self.rng.random_range(0..5)]);
                if self.rng.random_range(0..15) == 0 {
                    self.note("event lost", "");
                    self.rescan_at.get_or_insert(self.now + later * 10);
                } else {
                    self.events.push((self.now + later, path));
                }
            }
            let job = {
                let others = self.others.borrow();
                let is_open = |path: &RelativePath| {
                    !(others.is_sub_closed && path.display().to_string().starts_with("sub"))
                };
                let jobs = others.jobs.iter().filter(|(path, _)| is_open(path));
                jobs.map(|(path, job)| (job.due, path.display().to_string()))
                    .min()
            };
            let files = self.daemon.as_ref().map(|daemon| &daemon.files);
            let call = (self.events.iter().map(|(at, _)| *at))
                .chain(self.rescan_at)
                .chain(files.and_then(Files::wake_at))
                .min()
                .filter(|_| !self.is_busy);
            let is_job = job
                .as_ref()
                .is_some_and(|(at, _)| call.is_none_or(|call| *at <= call));
            let Some(next) = job
                .as_ref()
                .map(|(at, _)| *at)
                .into_iter()
                .chain(call)
                .min()
            else {
                break;
            };
            if next > end {
                break;
            }
            self.set_now(next.max(self.now));
            if is_job && let Some((_, path)) = job {
                let action = Action {
                    path: RelativePath::new(&path),
                    ..self.action()
                };
                self.others.borrow_mut().act(&self.root, action);
            } else {
                self.reconcile();
            }
        }
        self.set_now(end);
    }

    fn set_now(&mut self, now: Instant) {
        self.now = now;
        self.others.borrow_mut().now = now;
    }

    /// Whether the daemon and the peer know the same afterwards.
    fn sync(&mut self) -> bool {
        if !self.start() {
            return false;
        }
        let Some(daemon) = &mut self.daemon else {
            return false;
        };
        let before = PATHS.map(|path| text_of(daemon.files.doc(), &RelativePath::new(path)));
        loop {
            // Nothing leaves the daemon unsaved.
            let Ok(mut saved) = daemon.files.saved() else {
                return false;
            };
            let to_peer = saved.message(&mut daemon.sync);
            let to_daemon = self.peer.generate_sync_message(&mut self.peer_sync);
            if to_peer.is_none() && to_daemon.is_none() {
                // Out of scope, as in `reconcile`: typed here into a text the peer removed.
                for (path, text) in PATHS.iter().zip(before) {
                    if daemon
                        .files
                        .doc()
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
                    .files
                    .receive(message, &mut daemon.sync)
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

    /// Someone types on in the editor right after a saved edit, the daemon is killed before it
    /// writes the file, and the editor writes it, which has what it typed and maybe what peers did.
    fn editor_saves_without_daemon(&mut self) {
        // What a peer typed before would come in the middle.
        if self.git_runs || self.joining || self.trouble.is_some() || !self.sync() {
            return;
        }
        self.pass(Duration::from_secs(300));
        let path = self.path();
        let file = self.dir().join(&path);
        let is_idle = self.others.borrow().jobs.is_empty() && self.unanswered.is_empty();
        let Some(daemon) = &mut self.daemon else {
            return;
        };
        let Some(base) = text_of(daemon.files.doc(), &path) else {
            return;
        };
        if !is_idle || fs::read(&file).ok().as_deref() != Some(base.as_bytes()) {
            return;
        }
        let n_base = base.chars().count();
        let at = self.rng.random_range(0..=n_base);
        let type_some = |n: usize| -> String {
            let mut others = self.others.borrow_mut();
            std::iter::repeat_with(|| others.type_one())
                .take(n)
                .collect()
        };
        let (mine, more) = (type_some(self.rng.random_range(1..4)), type_some(2));
        // Until the editor has written the file, below, nobody has to have it.
        let typed = format!("{mine}{more}");
        self.others.borrow_mut().delete_all(typed.as_bytes());
        for (i, c) in mine.chars().enumerate() {
            self.n_edits += 1;
            let mut delta = TextDelta::default();
            delta.retain(at + i);
            delta.insert(&c.to_string());
            let edit = daemon
                .files
                .edit(&path, &delta, Some(("editor", self.n_edits)));
            assert!(edit.expect("the edit fits"));
        }
        // A peer types next to it, in between, or elsewhere.
        let is_told = self.rng.random_range(0..2) == 0;
        if self.rng.random_range(0..2) == 0 {
            if !self.sync() {
                return;
            }
            let Some(text) = text_of(&self.peer, &path) else {
                return;
            };
            let place = match self.rng.random_range(0..3) {
                0 => self.rng.random_range(0..=n_base),
                _ => at + self.rng.random_range(0..=mine.chars().count()),
            };
            let token = self.others.borrow_mut().type_one();
            if is_told && place == at + mine.chars().count() {
                // The editor puts more before it: nobody can tell whether it is the same text.
                self.others.borrow_mut().twice.insert(token);
            }
            self.peer.update_text(&insert(&text, token, place), &path);
            if !self.sync() {
                return;
            }
        }
        let Some(daemon) = &mut self.daemon else {
            return;
        };
        if daemon.files.saved().is_err() {
            return;
        }
        // A peer's deletion may just have come.
        let Some(whole) = text_of(daemon.files.doc(), &path) else {
            return;
        };
        self.kill();
        let last = mine.chars().last().expect("typed");
        let text = if is_told {
            whole.replace(last, &format!("{last}{more}"))
        } else {
            let (before, after): (String, String) = (
                base.chars().take(at).collect(),
                base.chars().skip(at).collect(),
            );
            format!("{before}{mine}{more}{after}")
        };
        self.note(
            "editor saves without daemon",
            &format!("{path}: {whole:?}, {text:?}"),
        );
        fs::write(file, text).expect("written");
        let mut others = self.others.borrow_mut();
        others.deleted.retain(|c| !typed.contains(*c));
        drop(others);
        self.rescan_at = Some(self.now);
        self.pass(Duration::from_secs(10));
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
        let mut n_refused = 0;
        self.unanswered.retain_mut(|(n, path, token, at)| {
            *n -= n_refused;
            let text = text_of(daemon.files.doc(), path).unwrap_or_default();
            let mut delta = TextDelta::default();
            delta.retain(*at % (text.chars().count() + 1));
            delta.insert(&token.to_string());
            let mut others = self.others.borrow_mut();
            match daemon.files.edit(path, &delta, Some(("editor", *n))) {
                Ok(true) => {}
                Ok(false) => others.note("edit sent again", ""),
                // An editor opens the file first; the daemon looks then, and may wait. Here it does
                // not type, and the next edit gets the number.
                Err(_) => {
                    others.deleted.insert(*token);
                    n_refused += 1;
                    return false;
                }
            }
            true
        });
        self.n_edits -= n_refused;
        if daemon.files.saved().is_ok() {
            let last = daemon.files.applied("editor").unwrap_or(0);
            self.unanswered.retain(|(n, ..)| *n > last);
        }
    }

    /// Another program writes the very text that the document has, as Git does that takes a peer's
    /// commit; then the peer may type on before the daemon looks.
    fn outside_writes_shared_text(&mut self) {
        if self.git_runs
            || self.joining
            || self.trouble.is_some()
            || !self.others.borrow().jobs.is_empty()
        {
            return;
        }
        self.pass(Duration::from_secs(300));
        if self.daemon.is_none() || !self.others.borrow().jobs.is_empty() {
            return;
        }
        self.peer_edits();
        for path in PATHS.map(RelativePath::new) {
            if let Some(daemon) = &self.daemon
                && let Some(shared) = text_of(daemon.files.doc(), &path)
            {
                self.note("outside", &format!("writes the shared text of {path}"));
                let file = self.dir().join(&path);
                fs::create_dir_all(file.parent().expect("has a parent")).expect("a directory");
                fs::write(file, shared).expect("write in place");
                self.others.borrow_mut().events.push(path);
            }
        }
        self.pass(Duration::from_secs(10));
    }

    fn start_trouble(&mut self) {
        let is_busy = |others: &Others| {
            let mut paths = others.jobs.keys();
            paths.any(|path| path.display().to_string().starts_with("sub"))
        };
        if self.trouble.is_some() || self.daemon.is_none() || is_busy(&self.others.borrow()) {
            return;
        }
        let trouble = match self.rng.random_range(0..5) {
            0 | 1 => Trouble::Sub(0o555),
            2 => Trouble::Sub(0o000),
            3 => Trouble::Staged,
            _ => Trouble::Lock,
        };
        self.note("trouble", &format!("{trouble:?}"));
        trouble.set(&self.root, true);
        let n_staged = sandbox::staged_names(&self.dir()).map_or(0, |names| names.len());
        self.n_staged_allowed = n_staged + PATHS.len();
        self.others.borrow_mut().is_sub_closed = matches!(trouble, Trouble::Sub(_));
        self.trouble = Some(trouble);
    }

    fn end_trouble(&mut self) {
        if let Some(trouble) = self.trouble.take() {
            self.others
                .borrow_mut()
                .log
                .push("no trouble any more".into());
            trouble.set(&self.root, false);
            self.others.borrow_mut().is_sub_closed = false;
        }
    }

    fn act(&mut self) {
        if self.joining && self.rng.random_range(0..10) == 0 && self.sync() {
            self.note("the join is complete", "");
            self.joining = false;
            self.rescan_at = Some(self.now);
        }
        match self.rng.random_range(0..45) {
            0..=2 => self.outside_writes_shared_text(),
            3..=5 => self.start_trouble(),
            6..=15 => self.end_trouble(),
            16 => self.editor_saves_without_daemon(),
            17..=19 => self.power_cut(),
            _ => {}
        }
        if self.trouble.is_some() && self.rng.random_range(0..2) == 0 {
            // Someone types on.
            for _ in 0..8 {
                self.editor_types();
                self.send_edits();
                self.pass(Duration::from_millis(150));
            }
        }
        if self.rng.random_range(0..2) == 0 {
            self.arm();
        }
        match self.rng.random_range(0..12) {
            0..=4 => {
                let action = self.action();
                self.others.borrow_mut().act(&self.root, action);
            }
            5..=7 => self.peer_edits(),
            8..=9 => {
                self.editor_types();
                self.send_edits();
            }
            10 if self.daemon.is_some() => {
                self.git_runs = !self.git_runs;
                self.note("Git starts or ends", &self.git_runs.to_string());
                if self.git_runs {
                    self.files().pause();
                } else {
                    self.files().resume();
                    self.rescan_at = Some(self.now);
                }
            }
            // The computer is busy: nobody calls.
            11 => {
                self.is_busy = true;
                self.pass(Duration::from_secs(10));
                self.is_busy = false;
            }
            _ => {}
        }
        if self.rng.random_range(0..4) != 0 {
            // Something else wakes the daemon.
            self.reconcile();
        }
        self.after_fault();
        let ms = [10, 150, 1000, 4000, 200_000][self.rng.random_range(0..5)];
        self.pass(Duration::from_millis(ms));
        fault::disarm();
        if let Some(daemon) = &self.daemon {
            for path in PATHS.map(RelativePath::new) {
                self.others.borrow_mut().log.push(format!(
                    "    {path}: document {:?}, disk {:?}",
                    text_of(daemon.files.doc(), &path),
                    fs::read(self.root.join("shared").join(&path))
                        .map(|bytes| lossy(&bytes).into_owned())
                        .ok(),
                ));
            }
        }
        if self.rng.random_range(0..12) == 0 {
            self.kill();
        }
    }

    fn check(&mut self) {
        self.end_trouble();
        if self.git_runs {
            self.git_runs = false;
            self.files().resume();
            self.rescan_at = Some(self.now);
        }
        if self.rng.random_range(0..3) == 0 {
            self.kill();
        }
        self.others.borrow_mut().log.push("the end".into());
        // Nobody helps from here on: whatever failed before is done because `wake_at` asks.
        self.pass(Duration::from_secs(300));
        self.send_edits();
        assert!(self.sync());
        if self.joining {
            self.joining = false;
            self.rescan_at = Some(self.now);
        }
        for _ in 0..2 {
            // The daemon's own files go after a while, too.
            self.pass(Duration::from_secs(300));
            assert!(self.sync());
        }
        assert!(self.others.borrow().jobs.is_empty());
        let heads = self.peer.get_heads();
        self.pass(Duration::from_secs(300));
        assert!(self.sync());
        assert_eq!(heads, self.peer.get_heads(), "still changing");
        // The text of the files, and of the copies made where text could not be merged.
        let (mut all, mut copies) = (String::new(), vec![]);
        let dir = self.dir();
        let daemon = self.daemon.as_ref().expect("runs");
        let paths: HashSet<_> = PATHS
            .map(RelativePath::new)
            .into_iter()
            .chain(daemon.files.doc().files())
            .collect();
        for path in &paths {
            let shared = daemon.files.doc().current_file_content(path);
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
                shared.map(lossy),
                fs::read(dir.join(path)).ok().as_deref().map(lossy),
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
                n == 1
                    || (n == 0 && (in_copy || others.deleted.contains(&token)))
                    || n == 2 && others.twice.contains(&token),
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
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut failed: BTreeMap<String, Vec<u64>> = BTreeMap::new();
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
        world.end_trouble();
        if let Err(panic) = run {
            if count {
                let text = panic.downcast_ref::<String>().map(String::as_str);
                let text = text.or_else(|| panic.downcast_ref::<&str>().copied());
                let text = text.unwrap_or("something else").chars();
                let start = text
                    .filter(|c| c.is_ascii() && *c != '\n')
                    .take(60)
                    .collect();
                failed.entry(start).or_default().push(seed);
                continue;
            }
            println!("seed {seed}:\n{}", world.others.borrow().log.join("\n"));
            std::panic::resume_unwind(panic);
        }
        for (kind, n) in &world.others.borrow().seen {
            *seen.entry(kind.clone()).or_default() += n;
        }
    }
    let n_failed: usize = failed.values().map(Vec::len).sum();
    println!("{only:?}: {n_failed} of {} runs failed", to - from);
    for (why, seeds) in &failed {
        let first = &seeds[..seeds.len().min(5)];
        println!("  {} x {why}: {first:?}", seeds.len());
    }
    assert_eq!(n_failed, 0);
    println!("{seen:#?}");
    for kind in [
        "kill",
        "power cut",
        "the user changes a file",
        "the deletion is done",
        "fault went off",
        "edit sent again",
        "editor saves without daemon",
        "trouble",
        "event lost",
    ] {
        assert!(seen.contains_key(kind), "{kind} never happened");
    }
}
