// SPDX-License-Identifier: AGPL-3.0-or-later

//! The disk of the simulation tests: a tree of files in memory, shared by the daemon (through
//! [`Disk`], wrapped in [`Faulted`](crate::sandbox::Faulted) so that every primitive is a point
//! where the world can make it fail, kill the daemon, or let another program act) and by the
//! world, which plays the other programs through the `raw_*` and `Outside` calls, never a point.
//!
//! What it models: names, directories, files with their bytes, modes, and inodes: a file keeps
//! its bytes under whatever names point to it (none, after an unlink), and a handle that was
//! opened earlier writes to its file wherever the name went (a rename or an exchange moves
//! names, not files). What it does not: symbolic links (the symlink tests run on the real disk),
//! permissions, times, sparse files beyond zero filling, power loss.

// The tree is locked for a whole primitive on purpose: a primitive is one atomic step.
#![allow(clippy::significant_drop_tightening, clippy::single_match_else)]

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use anyhow::{Result, bail};
use path_clean::PathClean;

use crate::config::AppConfig;
use crate::sandbox::{Disk, DiskError, DiskResult, FileKind, Kind, Rel, Stat, Writer};

type Id = usize;

enum Node {
    File { bytes: Vec<u8>, mode: u32 },
    Dir { entries: BTreeMap<OsString, Id> },
}

struct Tree {
    /// Node 0 is the base directory. Nodes are never freed: a file nobody names can be written
    /// through a handle.
    nodes: Vec<Node>,
    /// Makes the names `create_unique` gives.
    unique: u64,
    /// The files the daemon read since they were last written: what it knows of them.
    seen: BTreeSet<Id>,
    /// A path another program watches the daemon look for: the path, and whether the daemon
    /// looked there and found nothing.
    watched: Option<(Rel, bool)>,
}

fn not_a_directory() -> DiskError {
    DiskError::other("Not a directory (os error 20)")
}

fn is_a_directory() -> DiskError {
    DiskError::other("Is a directory (os error 21)")
}

fn not_found() -> DiskError {
    DiskError::new(Kind::NotFound, "No such file or directory (os error 2)")
}

impl Tree {
    fn new() -> Self {
        Self {
            nodes: vec![Node::Dir {
                entries: BTreeMap::new(),
            }],
            unique: 0,
            seen: BTreeSet::new(),
            watched: None,
        }
    }

    /// The daemon looked at `path` and found nothing there.
    fn missed(&mut self, path: &Rel) {
        if let Some((watched, missed)) = &mut self.watched {
            *missed |= watched == path;
        }
    }

    fn add(&mut self, node: Node) -> Id {
        self.nodes.push(node);
        self.nodes.len() - 1
    }

    fn entries(&self, dir: Id) -> DiskResult<&BTreeMap<OsString, Id>> {
        match self.nodes.get(dir) {
            Some(Node::Dir { entries }) => Ok(entries),
            _ => Err(not_a_directory()),
        }
    }

    fn entries_mut(&mut self, dir: Id) -> DiskResult<&mut BTreeMap<OsString, Id>> {
        match self.nodes.get_mut(dir) {
            Some(Node::Dir { entries }) => Ok(entries),
            _ => Err(not_a_directory()),
        }
    }

    fn walk(&self, path: &Rel) -> DiskResult<Id> {
        let mut at = 0;
        for component in path.as_path().components() {
            at = *self
                .entries(at)?
                .get(component.as_os_str())
                .ok_or_else(not_found)?;
        }
        Ok(at)
    }

    /// The directory a name is in, and the name.
    fn parent(&self, path: &Rel) -> DiskResult<(Id, OsString)> {
        let name = path
            .file_name()
            .ok_or_else(|| DiskError::other("Path has no file name inside the base directory"))?
            .to_owned();
        let dir = self.walk(&path.parent().unwrap_or_else(Rel::root))?;
        self.entries(dir)?;
        Ok((dir, name))
    }

    fn is_inside(&self, ancestor: Id, node: Id) -> bool {
        ancestor == node
            || match self.nodes.get(ancestor) {
                Some(Node::Dir { entries }) => {
                    entries.values().any(|child| self.is_inside(*child, node))
                }
                _ => false,
            }
    }

    /// A file to change: what the daemon read of it is no longer all there is.
    fn file(&mut self, id: Id) -> DiskResult<(&mut Vec<u8>, &mut u32)> {
        self.seen.remove(&id);
        match self.nodes.get_mut(id) {
            Some(Node::File { bytes, mode }) => Ok((bytes, mode)),
            _ => Err(is_a_directory()),
        }
    }

    fn rename(&mut self, from: &Rel, to: &Rel, replace: bool) -> DiskResult<()> {
        // Both directories are looked up before the names, as the system does.
        let (from_dir, from_name) = self.parent(from)?;
        let (to_dir, to_name) = self.parent(to)?;
        let id = *self
            .entries(from_dir)?
            .get(&from_name)
            .ok_or_else(not_found)?;
        if let Some(existing) = self.entries(to_dir)?.get(&to_name).copied() {
            if !replace {
                return Err(DiskError::new(Kind::Exists, "File exists (os error 17)"));
            }
            if existing == id {
                return Ok(());
            }
            match (&self.nodes[id], &self.nodes[existing]) {
                (Node::File { .. }, Node::File { .. }) => {}
                (Node::Dir { .. }, Node::Dir { entries }) if entries.is_empty() => {}
                (Node::Dir { .. }, Node::Dir { .. }) => {
                    return Err(DiskError::other("Directory not empty (os error 39)"));
                }
                (Node::File { .. }, Node::Dir { .. }) => return Err(is_a_directory()),
                (Node::Dir { .. }, Node::File { .. }) => return Err(not_a_directory()),
            }
        }
        if self.is_inside(id, to_dir) {
            return Err(DiskError::other("Invalid argument (os error 22)"));
        }
        self.entries_mut(from_dir)?.remove(&from_name);
        self.entries_mut(to_dir)?.insert(to_name, id);
        Ok(())
    }
}

/// The in-memory disk below `base`. Clones share the tree.
#[derive(Clone)]
pub struct SimDisk {
    base: PathBuf,
    tree: Arc<Mutex<Tree>>,
}

/// What a program with a file open can tell of it: its bytes, the first name below the base
/// directory that points to it (none once unlinked), and whether the daemon read it since it was
/// last written.
pub struct OutsideState {
    pub bytes: Vec<u8>,
    pub name: Option<PathBuf>,
    pub seen: bool,
}

/// A file another program has open.
pub struct Outside {
    id: Id,
    offset: usize,
}

impl SimDisk {
    pub fn new(base: &Path) -> Self {
        Self {
            base: base.to_path_buf(),
            tree: Arc::new(Mutex::new(Tree::new())),
        }
    }

    fn tree(&self) -> MutexGuard<'_, Tree> {
        self.tree.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn rel(name: &str) -> Rel {
        Rel::new(Path::new(name)).unwrap_or_else(|error| panic!("a bad test path: {error}"))
    }

    /// The file's bytes as another program sees them.
    pub fn raw_read(&self, name: &str) -> Option<Vec<u8>> {
        let tree = self.tree();
        let id = tree.walk(&Self::rel(name)).ok()?;
        match tree.nodes.get(id)? {
            Node::File { bytes, .. } => Some(bytes.clone()),
            Node::Dir { .. } => None,
        }
    }

    /// Creates or empties the file and writes it, in one step (the parent must exist).
    pub fn raw_write(&self, name: &str, bytes: &[u8]) {
        let result = self
            .create(&Self::rel(name))
            .and_then(|mut file| file.write_all(bytes));
        if let Err(error) = result {
            panic!("the other program cannot write {name}: {error}");
        }
    }

    pub fn raw_mkdir(&self, name: &str) {
        if let Err(error) = self.mkdir(&Self::rel(name)) {
            panic!("the other program cannot make {name}: {error}");
        }
    }

    pub fn raw_remove(&self, name: &str) -> bool {
        self.unlink(&Self::rel(name)).is_ok()
    }

    pub fn raw_exists(&self, name: &str) -> bool {
        self.tree().walk(&Self::rel(name)).is_ok()
    }
}

#[expect(dead_code, reason = "used by the worlds of the next commit")]
impl SimDisk {
    /// The names in a directory, sorted.
    pub fn raw_list(&self, dir: &str) -> Vec<String> {
        self.list(&Self::rel(dir))
            .unwrap_or_default()
            .into_iter()
            .map(|name| name.to_string_lossy().into_owned())
            .collect()
    }

    /// Opens an existing file, emptying it with `truncate`.
    pub fn open_outside(&self, name: &str, truncate: bool) -> Option<Outside> {
        let mut tree = self.tree();
        let id = tree.walk(&Self::rel(name)).ok()?;
        let (bytes, _) = tree.file(id).ok()?;
        if truncate {
            bytes.clear();
        }
        Some(Outside { id, offset: 0 })
    }

    /// Writes where the program's offset is, the way `write(2)` does, whatever names its file
    /// has now.
    pub fn outside_write(&self, file: &mut Outside, bytes: &[u8]) {
        if let Ok((contents, _)) = self.tree().file(file.id) {
            write_at(contents, file.offset, bytes);
            file.offset += bytes.len();
        }
    }

    /// Writes at the end of the file, as an `O_APPEND` handle does.
    pub fn outside_append(&self, file: &Outside, bytes: &[u8]) {
        if let Ok((contents, _)) = self.tree().file(file.id) {
            contents.extend_from_slice(bytes);
        }
    }

    /// What a program with a file open can tell of it now.
    pub fn outside_state(&self, file: &Outside) -> OutsideState {
        let tree = self.tree();
        let bytes = match tree.nodes.get(file.id) {
            Some(Node::File { bytes, .. }) => bytes.clone(),
            _ => vec![],
        };
        OutsideState {
            bytes,
            name: Self::name_of(&tree, 0, file.id, &PathBuf::new()),
            seen: tree.seen.contains(&file.id),
        }
    }

    /// From now on, notes whether the daemon looks for `name` and finds nothing.
    pub fn watch_missing(&self, name: &str) {
        self.tree().watched = Some((Self::rel(name), false));
    }

    /// Whether the daemon looked for the watched name and found nothing since the watch began
    /// or this was last asked.
    pub fn take_missed(&self) -> bool {
        self.tree()
            .watched
            .as_mut()
            .is_some_and(|(_, missed)| std::mem::take(missed))
    }

    fn name_of(tree: &Tree, dir: Id, id: Id, prefix: &Path) -> Option<PathBuf> {
        let Node::Dir { entries } = tree.nodes.get(dir)? else {
            return None;
        };
        for (name, child) in entries {
            let path = prefix.join(name);
            if *child == id {
                return Some(path);
            }
            if let Some(found) = Self::name_of(tree, *child, id, &path) {
                return Some(found);
            }
        }
        None
    }

    /// Every file with its bytes, for the report of a failing seed.
    pub fn dump(&self) -> String {
        fn walk(tree: &Tree, dir: Id, prefix: &Path, out: &mut Vec<String>) {
            if let Some(Node::Dir { entries }) = tree.nodes.get(dir) {
                for (name, id) in entries {
                    let path = prefix.join(name);
                    match &tree.nodes[*id] {
                        Node::File { bytes, .. } => out.push(format!(
                            "{}: {:?}",
                            path.display(),
                            String::from_utf8_lossy(bytes)
                        )),
                        Node::Dir { .. } => walk(tree, *id, &path, out),
                    }
                }
            }
        }
        let mut out = vec![];
        walk(&self.tree(), 0, Path::new(""), &mut out);
        out.join("\n")
    }
}

/// Writes at an offset, the way `write(2)` does: over what is there, past the end if need be.
fn write_at(contents: &mut Vec<u8>, offset: usize, bytes: &[u8]) {
    if contents.len() < offset {
        contents.resize(offset, 0);
    }
    let end = (offset + bytes.len()).min(contents.len());
    contents.splice(offset..end, bytes.iter().copied());
}

struct SimWriter {
    tree: Arc<Mutex<Tree>>,
    id: Id,
    offset: usize,
}

impl Writer for SimWriter {
    fn write_all(&mut self, bytes: &[u8]) -> DiskResult<()> {
        let mut tree = self.tree.lock().unwrap_or_else(PoisonError::into_inner);
        let (contents, _) = tree.file(self.id)?;
        write_at(contents, self.offset, bytes);
        self.offset += bytes.len();
        Ok(())
    }

    fn set_mode(&mut self, new_mode: u32) -> DiskResult<()> {
        let mut tree = self.tree.lock().unwrap_or_else(PoisonError::into_inner);
        let (_, mode) = tree.file(self.id)?;
        *mode = new_mode;
        Ok(())
    }
}

impl Disk for SimDisk {
    fn base(&self) -> &Path {
        &self.base
    }

    fn canonical_base(&self) -> PathBuf {
        self.base.clone()
    }

    fn relative(&self, absolute: &Path) -> Result<Rel> {
        if !absolute.is_absolute() {
            bail!("Path is not absolute.");
        }
        let clean = absolute.clean();
        if !clean.starts_with(&self.base) {
            bail!(
                "File path {} is not inside the base directory {}",
                clean.display(),
                self.base.display()
            );
        }
        Ok(Rel::new(clean.strip_prefix(&self.base)?)?)
    }

    fn read(&self, path: &Rel) -> DiskResult<Vec<u8>> {
        let mut tree = self.tree();
        let id = match tree.walk(path) {
            Ok(id) => id,
            Err(error) => {
                if error.kind == Kind::NotFound {
                    tree.missed(path);
                }
                return Err(error);
            }
        };
        let bytes = tree.file(id).map(|(bytes, _)| bytes.clone())?;
        tree.seen.insert(id);
        Ok(bytes)
    }

    fn stat(&self, path: &Rel) -> DiskResult<Option<Stat>> {
        let mut tree = self.tree();
        let Ok(id) = tree.walk(path) else {
            tree.missed(path);
            return Ok(None);
        };
        Ok(Some(match &tree.nodes[id] {
            Node::File { bytes, mode } => Stat {
                kind: FileKind::File,
                mode: 0o100_000 | mode,
                len: bytes.len() as u64,
            },
            Node::Dir { .. } => Stat {
                kind: FileKind::Dir,
                mode: 0o040_755,
                len: 0,
            },
        }))
    }

    fn list(&self, dir: &Rel) -> DiskResult<Vec<OsString>> {
        let tree = self.tree();
        let id = tree.walk(dir)?;
        Ok(tree.entries(id)?.keys().cloned().collect())
    }

    fn mkdir(&self, path: &Rel) -> DiskResult<()> {
        let mut tree = self.tree();
        let (dir, name) = tree.parent(path)?;
        match tree.entries(dir)?.get(&name).copied() {
            Some(existing) => match tree.nodes[existing] {
                Node::Dir { .. } => Ok(()),
                // What is there is no directory: the system says so when it looks at it.
                Node::File { .. } => Err(not_a_directory()),
            },
            None => {
                let id = tree.add(Node::Dir {
                    entries: BTreeMap::new(),
                });
                tree.entries_mut(dir)?.insert(name, id);
                Ok(())
            }
        }
    }

    fn create(&self, path: &Rel) -> DiskResult<Box<dyn Writer>> {
        let mut tree = self.tree();
        let (dir, name) = tree.parent(path)?;
        let id = match tree.entries(dir)?.get(&name).copied() {
            Some(existing) => {
                tree.file(existing)?.0.clear();
                existing
            }
            None => {
                let id = tree.add(Node::File {
                    bytes: vec![],
                    mode: 0o644,
                });
                tree.entries_mut(dir)?.insert(name, id);
                id
            }
        };
        Ok(Box::new(SimWriter {
            tree: self.tree.clone(),
            id,
            offset: 0,
        }))
    }

    fn create_unique(&self, dir: &Rel, prefix: &str) -> DiskResult<(Rel, Box<dyn Writer>)> {
        let mut tree = self.tree();
        let dir_id = tree.walk(dir)?;
        tree.entries(dir_id)?;
        let name = loop {
            tree.unique += 1;
            let name = OsString::from(format!("{prefix}{:06}", tree.unique));
            if !tree.entries(dir_id)?.contains_key(&name) {
                break name;
            }
        };
        let id = tree.add(Node::File {
            bytes: vec![],
            mode: 0o600,
        });
        tree.entries_mut(dir_id)?.insert(name.clone(), id);
        Ok((
            dir.join(&name)?,
            Box::new(SimWriter {
                tree: self.tree.clone(),
                id,
                offset: 0,
            }),
        ))
    }

    fn append(&self, path: &Rel, bytes: &[u8]) -> DiskResult<()> {
        let mut tree = self.tree();
        let id = tree.walk(path)?;
        tree.file(id)?.0.extend_from_slice(bytes);
        Ok(())
    }

    fn rename(&self, from: &Rel, to: &Rel) -> DiskResult<()> {
        self.tree().rename(from, to, true)
    }

    fn rename_noreplace(&self, from: &Rel, to: &Rel) -> DiskResult<()> {
        self.tree().rename(from, to, false)
    }

    fn exchange(&self, a: &Rel, b: &Rel) -> DiskResult<()> {
        let mut tree = self.tree();
        let (a_dir, a_name) = tree.parent(a)?;
        let (b_dir, b_name) = tree.parent(b)?;
        let a_id = *tree.entries(a_dir)?.get(&a_name).ok_or_else(not_found)?;
        let b_id = *tree.entries(b_dir)?.get(&b_name).ok_or_else(not_found)?;
        if a_id != b_id && (tree.is_inside(a_id, b_id) || tree.is_inside(b_id, a_id)) {
            return Err(DiskError::other("Invalid argument (os error 22)"));
        }
        tree.entries_mut(a_dir)?.insert(a_name, b_id);
        tree.entries_mut(b_dir)?.insert(b_name, a_id);
        Ok(())
    }

    fn unlink(&self, path: &Rel) -> DiskResult<()> {
        let mut tree = self.tree();
        let (dir, name) = tree.parent(path)?;
        let id = *tree.entries(dir)?.get(&name).ok_or_else(not_found)?;
        if matches!(tree.nodes[id], Node::Dir { .. }) {
            return Err(is_a_directory());
        }
        tree.entries_mut(dir)?.remove(&name);
        Ok(())
    }

    /// Every file but the ones in directories the walk of the real disk leaves out.
    fn enumerate_non_ignored_files(&self, _app_config: &AppConfig) -> Vec<PathBuf> {
        fn walk(tree: &Tree, dir: Id, prefix: &Path, out: &mut Vec<PathBuf>) {
            let Some(Node::Dir { entries }) = tree.nodes.get(dir) else {
                return;
            };
            for (name, id) in entries {
                let leaves_out = crate::git_forward::EXCLUDED_NAMES
                    .iter()
                    .any(|excluded| name == *excluded)
                    || name.as_encoded_bytes().ends_with(b"~");
                if leaves_out {
                    continue;
                }
                let path = prefix.join(name);
                match &tree.nodes[*id] {
                    Node::File { .. } => out.push(path),
                    Node::Dir { .. } => walk(tree, *id, &path, out),
                }
            }
        }
        let mut found = vec![];
        walk(&self.tree(), 0, &self.base, &mut found);
        found
    }

    fn ignored(&self, app_config: &AppConfig, absolute: &Path) -> Result<bool> {
        let path = self.absolute(&self.relative(absolute)?);
        Ok(!self.enumerate_non_ignored_files(app_config).contains(&path))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use rand::{RngExt, SeedableRng, rngs::StdRng};

    use super::*;
    use crate::sandbox::RealDisk;

    const NAMES: [&str; 8] = ["a", "b", "d", "d/x", "d/e", "d/e/y", "f", "d/e/y/z"];

    fn rel(name: &str) -> Rel {
        Rel::new(Path::new(name)).expect("a name")
    }

    /// What a primitive gave, as far as the algorithms look at it.
    #[derive(Debug, PartialEq)]
    enum Outcome {
        Done,
        Bytes(Vec<u8>),
        Names(Vec<OsString>),
        Looked(Option<(FileKind, Option<u64>)>),
        Failed(Kind),
    }

    fn outcome<T>(result: DiskResult<T>, ok: impl FnOnce(T) -> Outcome) -> Outcome {
        match result {
            Ok(value) => ok(value),
            Err(error) => Outcome::Failed(error.kind),
        }
    }

    /// Every file under the base directory with its bytes, and every directory.
    fn snapshot(disk: &dyn Disk, dir: &Rel, into: &mut BTreeMap<PathBuf, Option<Vec<u8>>>) {
        for name in disk.list(dir).expect("a directory") {
            let path = dir.join(&name).expect("a name");
            let stat = disk.stat(&path).expect("looks").expect("is there");
            if stat.kind == FileKind::Dir {
                into.insert(path.as_path().to_path_buf(), None);
                snapshot(disk, &path, into);
            } else {
                into.insert(path.as_path().to_path_buf(), disk.read(&path).ok());
            }
        }
    }

    /// The in-memory disk answers every primitive as the real one does, for random sequences of
    /// them on a few names (also the ones that make no sense: a rename into itself, a file as a
    /// directory, a name that is not there).
    #[test]
    fn the_in_memory_disk_answers_as_the_real_disk_does() {
        for seed in 0..60 {
            let mut rng = StdRng::seed_from_u64(seed);
            let temp = tempfile::tempdir().expect("a directory");
            let real = RealDisk::new(temp.path());
            let sim = SimDisk::new(Path::new("/teamtypev-sim-disk/differential"));
            for step in 0..300 {
                let a = rel(NAMES[rng.random_range(0..NAMES.len())]);
                let b = rel(NAMES[rng.random_range(0..NAMES.len())]);
                let bytes = format!("{seed}-{step}").into_bytes();
                let choice = rng.random_range(0..10);
                let ask = |disk: &dyn Disk| match choice {
                    0 => outcome(disk.mkdir(&a), |()| Outcome::Done),
                    1 => outcome(
                        disk.create(&a).and_then(|mut file| file.write_all(&bytes)),
                        |()| Outcome::Done,
                    ),
                    2 => outcome(disk.append(&a, &bytes), |()| Outcome::Done),
                    3 => outcome(disk.rename(&a, &b), |()| Outcome::Done),
                    4 => outcome(disk.rename_noreplace(&a, &b), |()| Outcome::Done),
                    5 => outcome(disk.exchange(&a, &b), |()| Outcome::Done),
                    6 => outcome(disk.unlink(&a), |()| Outcome::Done),
                    7 => outcome(disk.read(&a), Outcome::Bytes),
                    8 => outcome(disk.list(&a), Outcome::Names),
                    9 => outcome(disk.stat(&a), |stat| {
                        Outcome::Looked(stat.map(|stat| {
                            (stat.kind, (stat.kind == FileKind::File).then_some(stat.len))
                        }))
                    }),
                    _ => outcome(disk.stat(&a), |stat| {
                        Outcome::Looked(stat.map(|stat| {
                            (stat.kind, (stat.kind == FileKind::File).then_some(stat.len))
                        }))
                    }),
                };
                let (from_real, from_sim) = (ask(&real), ask(&sim));
                assert_eq!(
                    from_real, from_sim,
                    "seed {seed} step {step}: choice {choice} on {a:?} {b:?}"
                );
                let (mut on_real, mut on_sim) = (BTreeMap::new(), BTreeMap::new());
                snapshot(&real, &Rel::root(), &mut on_real);
                snapshot(&sim, &Rel::root(), &mut on_sim);
                assert_eq!(
                    on_real, on_sim,
                    "seed {seed} step {step}: choice {choice} on {a:?} {b:?}"
                );
            }
        }
    }

    /// A handle opened before a rename writes to the file wherever its name went, as on a real
    /// disk, and a replaced file keeps what a program that has it open writes later.
    #[test]
    fn a_write_through_an_old_handle_lands_in_the_moved_file() {
        let sim = SimDisk::new(Path::new("/teamtypev-sim-disk/handle"));
        sim.raw_write("a", b"old");
        let mut handle = sim.create(&rel("a")).expect("opened");
        sim.rename(&rel("a"), &rel("b")).expect("moved");
        handle.write_all(b"new").expect("written");
        assert_eq!(sim.raw_read("b"), Some(b"new".to_vec()));
        assert_eq!(sim.raw_read("a"), None);
    }

    /// The algorithms over the primitives, on either disk: replace keeping the displaced bytes
    /// and their base, remove keeping the removed bytes, put them back, clean up.
    fn the_algorithms_keep_and_clean_up(disk: &dyn Disk) {
        let base = disk.base().to_path_buf();
        let (a, dir) = (base.join("sub/a"), base.join(".teamtypev"));
        let names = |disk: &dyn Disk| -> Vec<String> {
            disk.list_dir(&dir)
                .iter()
                .map(|path| {
                    path.file_name()
                        .expect("a name")
                        .to_string_lossy()
                        .into_owned()
                })
                .collect()
        };
        assert_eq!(disk.replace_file(&a, b"one").expect("created"), None);
        assert_eq!(disk.read_file(&a).expect("read"), b"one");
        assert_eq!(names(disk), Vec::<String>::new(), "no staged file stays");

        let (displaced, kept) = disk
            .replace_file_keeping(&a, b"two", Some("displaced-61-"), Some(b"one"))
            .expect("replaced");
        assert_eq!(displaced, Some(b"one".to_vec()));
        let kept = kept.expect("kept");
        assert_eq!(disk.read_file(&a).expect("read"), b"two");
        assert_eq!(disk.read_file(&kept).expect("read"), b"one");
        assert_eq!(
            disk.read_file(&kept.with_extension("base")).expect("base"),
            b"one"
        );
        assert_eq!(names(disk).len(), 2);
        disk.remove_displaced(&kept);
        assert_eq!(names(disk), Vec::<String>::new());

        let (removed, taken) = disk
            .remove_file_returning(&a, Some("removed-61-"))
            .expect("removed");
        let taken = taken.expect("kept");
        assert_eq!(removed, b"two");
        assert!(!disk.exists(&a).expect("looked"));
        disk.restore_taken(&taken, &a).expect("put back");
        assert_eq!(disk.read_file(&a).expect("read"), b"two");
        assert_eq!(names(disk), Vec::<String>::new());

        let (removed, taken) = disk
            .remove_file_returning(&a, Some("removed-61-"))
            .expect("removed");
        let taken = taken.expect("kept");
        assert_eq!(removed, b"two");
        disk.write_file(&a, b"another program's").expect("written");
        assert!(
            disk.restore_taken(&taken, &a).is_err(),
            "a file is there by now"
        );
        assert_eq!(disk.read_file(&a).expect("read"), b"another program's");
        disk.remove_displaced(&taken);

        let (removed, taken) = disk.remove_file_returning(&a, None).expect("removed");
        assert_eq!((removed, taken), (b"another program's".to_vec(), None));
        assert_eq!(names(disk), Vec::<String>::new());
        assert!(disk.remove_file_returning(&a, None).is_err());
        assert_eq!(
            names(disk),
            Vec::<String>::new(),
            "a failed removal leaves nothing"
        );

        disk.write_file(&a, b"ab").expect("written");
        disk.append_file(&a, b"cd").expect("appended");
        assert_eq!(disk.read_file(&a).expect("read"), b"abcd");
        assert!(disk.append_file(&base.join("missing"), b"x").is_err());
        assert!(disk.read_file(&base.join("../outside")).is_err());
    }

    #[test]
    fn the_algorithms_keep_and_clean_up_on_both_disks() {
        let temp = tempfile::tempdir().expect("a directory");
        the_algorithms_keep_and_clean_up(&RealDisk::new(temp.path()));
        the_algorithms_keep_and_clean_up(&SimDisk::new(Path::new(
            "/teamtypev-sim-disk/algorithms",
        )));
    }
}
