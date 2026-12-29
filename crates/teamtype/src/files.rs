// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! The shared files on the disk: asks `file_core` what to do, and does it. One procedure for every
//! cause: a watcher event, a peer's or an editor's change, a rescan, the end of a Git command, a
//! retry and a restart all call [`Files::reconcile`]. Design: `docs/file-store.md`.
//!
//! The rule that this file must keep: what others can see (a file, an answer to an editor, a
//! message to a peer) happens only after [`Files::save`] succeeded.

use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use rand::RngExt;
use tracing::warn;

use crate::document::{self, Document};
use crate::file_core::{Act, Content, Event, Look, Merge, Staged, State, same, step};
use crate::path::RelativePath;
use crate::sandbox;
use crate::store::{Changes, Store};
use crate::trash;
use crate::types::{FileTextDelta, TextDelta, checked_diff};

/// Another program that writes the file again and again must not keep the daemon here.
const MAX_LOOKS: usize = 16;

#[derive(Debug)]
pub struct Files {
    base_dir: PathBuf,
    store: Store,
    /// As in memory; a file without a state is `Clean { base: None }`, one never seen.
    states: HashMap<RelativePath, State>,
    applied: HashMap<String, u64>,
    // Not saved yet:
    changes: Vec<u8>,
    changed_states: HashSet<RelativePath>,
    changed_sessions: HashSet<String>,
    /// Staged files that no state needs any more once the states are saved.
    drops: Vec<u64>,
    /// For the editors, once saved.
    edits: Vec<FileTextDelta>,
    /// The last save failed: what is on the disk is not known.
    save_failed: bool,
    n_trashed: u64,
}

impl Files {
    /// Opens the store of `base_dir` and gives the saved document (empty: none is saved).
    /// Afterwards every file of the document and every one on the disk needs a `reconcile`.
    ///
    /// # Errors
    ///
    /// See [`Store::open`]. Nothing is changed then.
    pub fn open(base_dir: &Path) -> Result<(Self, Vec<u8>)> {
        if sandbox::pin_base_dir(base_dir).is_none() {
            bail!(
                "'{}' cannot be told from another directory",
                base_dir.display()
            );
        }
        let (store, saved) = Store::open(base_dir)?;
        let needed: HashSet<u64> = saved
            .files
            .values()
            .filter_map(|state| match state {
                State::Intent { staged, .. } => Some(staged.name),
                State::Clean { .. } => None,
            })
            .collect();
        let mut files = Self {
            base_dir: base_dir.to_path_buf(),
            store,
            states: saved.files,
            applied: saved.applied,
            changes: vec![],
            changed_states: HashSet::new(),
            changed_sessions: HashSet::new(),
            drops: sandbox::staged_names(base_dir)?,
            edits: vec![],
            save_failed: false,
            n_trashed: 0,
        };
        if saved.copied {
            files.find_copied_staged_files();
        }
        files.drops.retain(|name| !needed.contains(name));
        files.drop_unneeded();
        Ok((files, saved.changes))
    }

    /// In a copy of the shared directory no file has the inode number it had. A staged file that
    /// still has all the bytes staged there was not exchanged: its new number is taken over.
    fn find_copied_staged_files(&mut self) {
        for (path, state) in &mut self.states {
            if let State::Intent {
                new: Some(new),
                staged,
                ..
            } = state
                && let Look::File { id, bytes } = sandbox::look_staged(&self.base_dir, staged.name)
                && bytes == *new
            {
                staged.id = Some(id);
                self.changed_states.insert(path.clone());
            }
        }
    }

    /// The files that have a state: with those of the document and those on the disk, all that a
    /// rescan must reconcile.
    pub fn known(&self) -> impl Iterator<Item = &RelativePath> {
        self.states.keys()
    }

    /// Whether edit `n` of this editor session is applied already, maybe before a restart.
    #[must_use]
    pub fn is_applied(&self, session: &str, n: u64) -> bool {
        self.applied.get(session).is_some_and(|last| n <= *last)
    }

    /// To call together with the change of the document that edit `n` makes.
    pub fn set_applied(&mut self, session: &str, n: u64) {
        self.applied.insert(session.to_string(), n);
        self.changed_sessions.insert(session.to_string());
    }

    /// Edits that merging outside changes made in the document, for the editors.
    ///
    /// # Errors
    ///
    /// When they cannot be saved; they are kept for the next call.
    pub fn take_edits(&mut self, doc: &mut Document) -> Result<Vec<FileTextDelta>> {
        self.save(doc)?;
        Ok(std::mem::take(&mut self.edits))
    }

    /// Saves everything that is not saved yet, in one transaction, and waits for the disk; does
    /// nothing if there is nothing. To call before anything leaves the daemon.
    pub fn save(&mut self, doc: &mut Document) -> Result<()> {
        self.changes.extend(doc.save_incremental());
        if self.save_failed
            || !self.changes.is_empty()
            || !self.changed_states.is_empty()
            || !self.changed_sessions.is_empty()
        {
            let all = self.store.wants_all().then(|| doc.save());
            let clean = State::Clean { base: None };
            let files = self
                .changed_states
                .iter()
                .map(|path| (path, self.states.get(path).unwrap_or(&clean)));
            let applied = self
                .changed_sessions
                .iter()
                .map(|session| (session.as_str(), self.applied[session]));
            let changes = all
                .as_deref()
                .map_or(Changes::Added(&self.changes), Changes::All);
            self.save_failed = true;
            self.store.save(changes, files, applied)?;
            self.save_failed = false;
            self.changes.clear();
            self.changed_states.clear();
            self.changed_sessions.clear();
        }
        self.drop_unneeded();
        Ok(())
    }

    fn drop_unneeded(&mut self) {
        // What cannot be removed now is found again at the next start.
        for name in std::mem::take(&mut self.drops) {
            match sandbox::drop_staged(&self.base_dir, name) {
                Ok(None) => {}
                Ok(Some(lost)) => warn!(
                    "Something that is no readable file was in the place of a shared file; it is kept at {}",
                    lost.display()
                ),
                Err(error) => warn!("Could not remove a staged file: {error:#}"),
            }
        }
    }

    /// Brings the document and these files together: merges what other programs changed, then
    /// puts the document's text on the disk. Not to call while Git runs, or once the shared
    /// directory is gone; afterwards every file may need it. `joining`: see `Event::Place`.
    ///
    /// Reads every file, and compares it with its base. One save for all files together; one more
    /// `fsync` for each file it writes, and one for each directory with such files.
    ///
    /// # Errors
    ///
    /// The last thing that failed. The other files are done; call again later for all of them.
    pub fn reconcile(
        &mut self,
        doc: &mut Document,
        paths: impl IntoIterator<Item = RelativePath>,
        joining: bool,
    ) -> Result<()> {
        let mut result = Ok(());
        let mut paths: VecDeque<RelativePath> = paths.into_iter().collect();
        // Each once, also if it was asked for twice: a second exchange would undo the first.
        let mut staged = HashSet::new();
        while let Some(path) = paths.pop_front() {
            match self.prepare(doc, &path, joining, &mut paths) {
                Ok(true) => drop(staged.insert(path)),
                Ok(false) => {}
                Err(error) => result = Err(error.context(format!("Shared file {path}"))),
            }
        }
        self.save(doc)?;
        let mut directories = HashSet::new();
        for path in staged {
            directories.extend(self.base_dir.join(&path).parent().map(Path::to_path_buf));
            if let Err(error) = self.exchange(&path) {
                result = Err(error.context(format!("Could not write shared file {path}")));
            }
        }
        for directory in directories {
            if let Err(error) = sandbox::sync_directory(&self.base_dir, &directory) {
                result = Err(error.context(format!("Could not save '{}'", directory.display())));
            }
        }
        result
    }

    fn exchange(&self, path: &RelativePath) -> Result<()> {
        let Some(State::Intent { new, staged, .. }) = self.states.get(path) else {
            return Ok(());
        };
        let place = self.base_dir.join(path);
        sandbox::exchange_staged(&self.base_dir, staged.name, &place, new.is_none())
    }

    /// Takes steps until nothing is left to do (`false`) or only the exchange is (`true`).
    fn prepare(
        &mut self,
        doc: &mut Document,
        path: &RelativePath,
        joining: bool,
        more: &mut VecDeque<RelativePath>,
    ) -> Result<bool> {
        let place = self.base_dir.join(path);
        for _ in 0..MAX_LOOKS {
            let event = match self.states.get(path) {
                Some(State::Intent { staged, .. }) => {
                    Event::Stage(sandbox::look_staged(&self.base_dir, staged.name))
                }
                _ => Event::Place {
                    look: sandbox::look(&self.base_dir, &place),
                    shared: shared(doc, path),
                    joining,
                },
            };
            if matches!(
                event,
                Event::Stage(Look::Unknown)
                    | Event::Place {
                        look: Look::Unknown | Look::Strange { .. },
                        ..
                    }
            ) {
                bail!("cannot tell what is there");
            }
            let (merged, act) = self.take(doc, path, event, more);
            match act {
                Act::Nothing if merged => {}
                Act::Nothing => return Ok(false),
                Act::Drop(name) => self.drops.push(name),
                Act::SetAside => self.set_aside(doc, path)?,
                Act::Stage { new } => {
                    let name = rand::rng().random();
                    let id = match &new {
                        Some(bytes) => Some(sandbox::stage(&self.base_dir, name, bytes, &place)?),
                        None => None,
                    };
                    let staged = Staged { name, id };
                    self.take(doc, path, Event::Staged { new, staged }, more);
                    return Ok(true);
                }
                Act::Exchange => return Ok(true),
            }
        }
        bail!("another program keeps changing it")
    }

    /// Takes one step in memory; whether it merged, and what it wants done.
    fn take(
        &mut self,
        doc: &mut Document,
        path: &RelativePath,
        event: Event,
        more: &mut VecDeque<RelativePath>,
    ) -> (bool, Act) {
        let state = self
            .states
            .remove(path)
            .unwrap_or(State::Clean { base: None });
        let changes = !matches!(event, Event::Place { .. });
        let step = step(state, event);
        if step.state != (State::Clean { base: None }) {
            self.states.insert(path.clone(), step.state);
        }
        if changes || step.merge.is_some() {
            self.changed_states.insert(path.clone());
        }
        let merged = step.merge.is_some();
        if let Some(outside) = step.merge {
            let Merged { content, copy } = merge(outside, shared(doc, path));
            if let Some(copy) = copy {
                let name = free_copy_name(&self.base_dir, doc, path);
                put(doc, &name, Some(copy));
                more.push_back(name);
            }
            self.keep_text_before_loss(doc, path, content.as_deref());
            if let Some(delta) = put(doc, path, content) {
                self.edits.push(FileTextDelta {
                    file_path: path.clone(),
                    delta,
                });
            }
        }
        (merged, step.act)
    }

    /// See `trash`.
    fn keep_text_before_loss(&mut self, doc: &Document, path: &RelativePath, new: Option<&[u8]>) {
        if let Some(document::Content::String(text)) = doc.current_file_content(path)
            && trash::mostly_replaced(text, &String::from_utf8_lossy(new.unwrap_or_default()))
        {
            self.n_trashed += 1;
            trash::keep(&self.base_dir, path, text, self.n_trashed);
        }
    }

    /// The user's own file, which a first join found, moves next to the shared one.
    fn set_aside(&self, doc: &Document, path: &RelativePath) -> Result<()> {
        let copy = free_copy_name(&self.base_dir, doc, path);
        warn!(
            "Your {path} differs from the shared one, which takes its place. Yours is kept as {copy}."
        );
        sandbox::rename_file(
            &self.base_dir,
            &self.base_dir.join(path),
            &self.base_dir.join(&copy),
        )
    }
}

fn free_copy_name(base_dir: &Path, doc: &Document, path: &RelativePath) -> RelativePath {
    let mut counter = 1;
    loop {
        let copy = doc.conflict_copy(path, counter);
        if !doc.file_exists(&copy)
            && !matches!(
                sandbox::look(base_dir, &base_dir.join(&copy)),
                Look::File { .. } | Look::Strange { .. }
            )
        {
            return copy;
        }
        counter += 1;
    }
}

fn shared(doc: &Document, path: &RelativePath) -> Content {
    doc.current_file_content(path).map(|content| match content {
        document::Content::String(text) => text.clone().into_bytes(),
        document::Content::Bytes(bytes) => bytes.clone(),
    })
}

/// Makes `content` the document's content of the file; the edit, if it was and stays text.
fn put(doc: &mut Document, path: &RelativePath, content: Content) -> Option<TextDelta> {
    match content.map(String::from_utf8) {
        None => doc.remove_file(path),
        Some(Ok(text)) => {
            if matches!(
                doc.current_file_content(path),
                Some(document::Content::Bytes(_))
            ) {
                doc.set_file(document::Content::String(text), path);
            } else {
                return doc.update_text(&text, path);
            }
        }
        Some(Err(error)) => {
            doc.set_file(document::Content::Bytes(error.into_bytes()), path);
        }
    }
    None
}

#[derive(Debug, PartialEq, Eq)]
struct Merged {
    content: Content,
    /// The shared content, if it cannot be merged with the outside one: it gets a file of its own.
    copy: Content,
}

/// Merges an outside change into the document's content `shared`, which was made from the same
/// base. Text that either side typed stays. If one side deleted the file and the other changed it,
/// the changed one stays.
fn merge(Merge { base, outside }: Merge, shared: Content) -> Merged {
    let only = |content| Merged {
        content,
        copy: None,
    };
    // Both made the same change, for example Git took a peer's commit: it is one change.
    if same(&outside, &shared) || same(&base, &shared) {
        return only(outside);
    }
    let (Some(outside), Some(shared)) = (&outside, &shared) else {
        return only(outside.or(shared));
    };
    let texts = (
        std::str::from_utf8(base.as_deref().unwrap_or_default()),
        std::str::from_utf8(outside),
        std::str::from_utf8(shared),
    );
    if let (Ok(base), Ok(outside), Ok(shared)) = texts {
        let delta = |to| -> operational_transform::OperationSeq {
            TextDelta::from(checked_diff(base, to)).into()
        };
        let (_, change) = delta(shared)
            .transform(&delta(outside))
            .expect("both are made from the same base");
        let text = TextDelta::from(change)
            .apply_to(shared)
            .expect("the transformed change fits the shared text");
        only(Some(text.into_bytes()))
    } else {
        Merged {
            content: Some(outside.clone()),
            copy: Some(shared.clone()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::document::Content as Shared;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

    #[expect(clippy::unnecessary_wraps)]
    fn text(text: &str) -> Content {
        Some(text.as_bytes().to_vec())
    }

    struct Folder {
        root: tempfile::TempDir,
        doc: Document,
        files: Files,
        path: RelativePath,
    }

    impl Folder {
        fn new() -> Self {
            let root = tempfile::tempdir().expect("a folder");
            fs::create_dir(root.path().join("s")).expect("a folder");
            let (files, _) = Files::open(&root.path().join("s")).expect("opens");
            let (doc, path) = (Document::default(), RelativePath::new("f"));
            Self {
                root,
                doc,
                files,
                path,
            }
        }

        fn file(&self) -> PathBuf {
            self.root.path().join("s/f")
        }

        fn reconcile(&mut self, joining: bool) -> Result<()> {
            self.files
                .reconcile(&mut self.doc, [self.path.clone()], joining)
        }

        fn shares(&mut self, text: &str) {
            self.doc.update_text(text, &self.path);
        }

        fn shared(&self) -> Option<&Shared> {
            self.doc.current_file_content(&self.path)
        }
    }

    #[test]
    fn merges() {
        let same = |content| Merged {
            content,
            copy: None,
        };
        for (base, outside, shared, merged) in [
            // One side changed.
            (text("a"), text("ab"), text("a"), same(text("ab"))),
            (text("a"), None, text("a"), same(None)),
            // Both made the same change.
            (text("a"), text("ab"), text("ab"), same(text("ab"))),
            // Both changed, or made the file.
            (
                text("a\n"),
                text("a\nb\n"),
                text("c\na\n"),
                same(text("c\na\nb\n")),
            ),
            (None, text("a"), text("a"), same(text("a"))),
            // One side deleted the file: the change wins.
            (text("a"), text("ab"), None, same(text("ab"))),
            (text("a"), None, text("ab"), same(text("ab"))),
            // Bytes that are not text take the place, and the text both had moves aside.
            (
                text("a"),
                Some(vec![0xff]),
                text("ab"),
                Merged {
                    content: Some(vec![0xff]),
                    copy: text("ab"),
                },
            ),
            (
                text("a"),
                Some(vec![0xff]),
                text("a"),
                same(Some(vec![0xff])),
            ),
        ] {
            let label = format!("{base:?} {outside:?} {shared:?}");
            assert_eq!(merge(Merge { base, outside }, shared), merged, "{label}");
        }
    }

    /// A first join: the shared file takes its place, and the user's own is kept next to it.
    #[test]
    fn a_joiners_own_file_is_set_aside() {
        let mut folder = Folder::new();
        fs::write(folder.file(), "mine").expect("written");
        folder.reconcile(true).expect("works");
        assert_eq!(
            folder.shared(),
            None,
            "not shared before the join is complete"
        );
        folder.shares("theirs");
        folder.reconcile(true).expect("works");
        assert_eq!(fs::read_to_string(folder.file()).expect("there"), "theirs");
        assert_eq!(folder.shared(), Some(&Shared::String("theirs".into())));
        let copy = folder.doc.conflict_copy(&folder.path, 1);
        let copy = folder.root.path().join("s").join(&copy);
        assert_eq!(fs::read_to_string(copy).expect("there"), "mine");
    }

    /// A folder that is moved away, and its empty mount point, delete nothing for anyone.
    #[test]
    fn a_missing_or_replaced_folder_deletes_nothing() {
        for replaced in [false, true] {
            let mut folder = Folder::new();
            fs::write(folder.file(), "text").expect("written");
            folder.reconcile(false).expect("works");
            let base = folder.root.path().join("s");
            fs::rename(&base, folder.root.path().join("moved")).expect("moved");
            if replaced {
                fs::create_dir(&base).expect("another folder");
            }
            folder.shares("text2");
            folder.reconcile(false).expect_err("the folder is gone");
            assert_eq!(folder.shared(), Some(&Shared::String("text2".into())));
            assert_eq!(base.exists(), replaced);
            assert!(!replaced || fs::read_dir(&base).expect("read").next().is_none());
        }
    }

    /// `rm -r .teamtypev` while the daemon runs: nothing is written to a store that is gone, and a
    /// missing staged file is not taken for an exchange.
    #[test]
    fn a_deleted_store_stops_every_write() {
        let mut folder = Folder::new();
        folder.shares("one");
        folder.reconcile(false).expect("works");
        fs::remove_dir_all(folder.root.path().join("s/.teamtypev")).expect("removed");
        folder.shares("one two");
        folder.reconcile(false).expect_err("no store");
        folder
            .files
            .take_edits(&mut folder.doc)
            .expect_err("no store");
        assert_eq!(fs::read_to_string(folder.file()).expect("there"), "one");
        assert_eq!(folder.shared(), Some(&Shared::String("one two".into())));
    }

    /// What is no readable file is neither read as a deletion, nor written over, nor deleted.
    #[test]
    fn strange_things_stay() {
        let mut folder = Folder::new();
        folder.shares("one");
        folder.reconcile(false).expect("works");
        fs::remove_file(folder.file()).expect("removed");
        fs::create_dir(folder.file()).expect("a directory");
        folder.shares("one two");
        folder.reconcile(false).expect_err("a directory is there");
        assert_eq!(folder.shared(), Some(&Shared::String("one two".into())));
        // It came there right before the exchange.
        fs::remove_dir(folder.file()).expect("removed");
        folder.shares("three");
        fs::write(folder.file(), "one").expect("written");
        folder.reconcile(false).expect("works");
        let Some(State::Intent { staged, .. }) = folder.files.states.get(&folder.path) else {
            panic!("the exchange is not settled yet");
        };
        let staged = folder
            .root
            .path()
            .join(format!("s/.teamtypev/doc/staged/{:016x}", staged.name));
        fs::remove_file(&staged).expect("removed");
        std::os::unix::fs::symlink("/elsewhere", &staged).expect("a link");
        folder.reconcile(false).expect("works");
        assert_eq!(fs::read_to_string(folder.file()).expect("there"), "three");
        let kept = folder.root.path().join("s/.teamtypev").join(format!(
            "lost-{}",
            staged
                .file_name()
                .and_then(|name| name.to_str())
                .expect("a name")
        ));
        assert!(kept.is_symlink());
    }

    /// A folder copied while a write was half done: either side of the exchange is recognized,
    /// though no inode number is the same.
    #[test]
    fn a_copied_folder_goes_on() {
        for exchanged in [false, true] {
            let mut folder = Folder::new();
            fs::write(folder.file(), "a\n").expect("written");
            folder.reconcile(false).expect("works");
            folder.shares("a\nb\n");
            if exchanged {
                folder.reconcile(false).expect("works");
            } else {
                let base = folder.root.path().join("s");
                let path = folder.path.clone();
                assert!(
                    folder
                        .files
                        .prepare(&mut folder.doc, &path, false, &mut VecDeque::new())
                        .expect("works")
                );
                folder.files.save(&mut folder.doc).expect("works");
                assert_eq!(fs::read(base.join("f")).expect("there"), b"a\n");
            }
            let copy = folder.root.path().join("copy");
            let from = folder.root.path().join("s");
            for dir in ["", ".teamtypev", sandbox::STORE_DIR, sandbox::STAGED_DIR] {
                fs::create_dir(copy.join(dir)).expect("made");
                for entry in fs::read_dir(from.join(dir)).expect("read") {
                    let entry = entry.expect("read");
                    if entry.path().is_file() {
                        fs::copy(entry.path(), copy.join(dir).join(entry.file_name()))
                            .expect("copied");
                    }
                }
            }
            let (mut files, saved) = Files::open(&copy).expect("opens");
            let mut doc = Document::load(&saved);
            files
                .reconcile(&mut doc, [folder.path.clone()], false)
                .expect("works");
            files
                .reconcile(&mut doc, [folder.path.clone()], false)
                .expect("works");
            assert_eq!(
                doc.current_file_content(&folder.path),
                Some(&Shared::String("a\nb\n".into()))
            );
            assert_eq!(fs::read(copy.join("f")).expect("there"), b"a\nb\n");
        }
    }

    /// Another program empties a file: its text is in the trash.
    #[test]
    fn text_that_goes_is_kept_in_the_trash() {
        let mut folder = Folder::new();
        folder.shares(&"text\n".repeat(20));
        folder.reconcile(false).expect("works");
        fs::write(folder.file(), "").expect("written");
        folder.reconcile(false).expect("works");
        assert_eq!(folder.shared(), Some(&Shared::String(String::new())));
        let trash = fs::read_dir(folder.root.path().join("s/.teamtypev/trash")).expect("there");
        assert_eq!(trash.count(), 1);
    }

    #[test]
    fn a_file_asked_for_twice_is_exchanged_once() {
        let mut folder = Folder::new();
        fs::write(folder.file(), "one").expect("written");
        folder.reconcile(false).expect("works");
        folder.shares("one two");
        let paths = [folder.path.clone(), folder.path.clone()];
        folder
            .files
            .reconcile(&mut folder.doc, paths, false)
            .expect("works");
        assert_eq!(fs::read_to_string(folder.file()).expect("there"), "one two");
    }

    #[test]
    fn permissions_stay() {
        let mut folder = Folder::new();
        fs::write(folder.file(), "#!/bin/sh\n").expect("written");
        fs::set_permissions(folder.file(), fs::Permissions::from_mode(0o750)).expect("set");
        folder.reconcile(false).expect("works");
        folder.shares("#!/bin/sh\necho\n");
        folder.reconcile(false).expect("works");
        let mode = fs::metadata(folder.file())
            .expect("there")
            .permissions()
            .mode();
        assert_eq!(mode & 0o777, 0o750);
    }

    /// Prints what one typed character costs: `cargo test -- --ignored cost_of_typing --nocapture`.
    /// `TMPDIR` picks the disk.
    #[test]
    #[ignore = "a measurement"]
    fn cost_of_typing() {
        const N: usize = 300;
        let mut line = "All work and no play makes Jack a dull boy.\n".to_string();
        line.push('\n');
        for n_bytes in [1_000, 50_000, 1_000_000] {
            let mut folder = Folder::new();
            let mut content = line.repeat(n_bytes / line.len());
            folder.shares(&content);
            folder.reconcile(false).expect("works");
            let mut times_us = [vec![], vec![]];
            for n in 0..N {
                content.push(if n % 50 == 49 { '\n' } else { 'x' });
                folder.shares(&content);
                folder.files.set_applied("editor", n as u64);
                let start = std::time::Instant::now();
                folder.files.save(&mut folder.doc).expect("works");
                times_us[0].push(start.elapsed().as_micros());
                folder.reconcile(false).expect("works");
                times_us[1].push(start.elapsed().as_micros());
            }
            for (what, times_us) in ["saved, can be answered", "and in the file"]
                .iter()
                .zip(&mut times_us)
            {
                times_us.sort_unstable();
                println!(
                    "{n_bytes} bytes, {what}: median {} µs, 95th percentile {} µs",
                    times_us[N / 2],
                    times_us[N * 95 / 100]
                );
            }
        }
        // A join.
        let mut folder = Folder::new();
        let paths: Vec<_> = (0..1000)
            .map(|n| RelativePath::new(&format!("d/{n}")))
            .collect();
        for path in &paths {
            folder.doc.update_text(&line.repeat(100), path);
        }
        // Encoding the text for the document takes longer; a joiner receives it encoded.
        folder.files.save(&mut folder.doc).expect("works");
        let start = std::time::Instant::now();
        folder
            .files
            .reconcile(&mut folder.doc, paths, false)
            .expect("works");
        println!(
            "1000 new files of {} bytes: {:?}",
            line.len() * 100,
            start.elapsed()
        );
    }
}
