// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! The shared files on the disk: asks `file_core` what to do, and does it. One procedure for every
//! cause: a watcher event, a peer's or an editor's change, a rescan, the end of a Git command, a
//! retry, a timer and a restart all call [`Files::reconcile`]. Design: `docs/file-store.md`.
//!
//! The rule that this file must keep: what others can see (a file, an answer to an editor, a
//! message to a peer) happens only after [`Files::save`] succeeded.

use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime};

use anyhow::{Result, bail};
use rand::RngExt;
use tracing::warn;

use crate::document::{self, Document};
use crate::file_core::{
    Act, Content, Event, Look, Merge, Staged, State, Watched, same, step, watch,
};
use crate::path::RelativePath;
use crate::sandbox::{self, Move, Stamp};
use crate::store::{Changed, Changes, Displaced, Entry, Store};
use crate::trash;
use crate::types::{FileTextDelta, TextDelta, TextOp, checked_diff};

/// A content that stays the same for so long is one that somebody meant, not the middle of a save.
/// Programs take less than 1 ms from one write to the next.
pub const QUIET: Duration = Duration::from_millis(200);
/// The same for a file that is gone or empty. Neovim with a backup renames the file away, waits
/// twice for the disk, and only then makes it anew: more than 150 ms were seen on a busy disk.
pub const QUIET_WITHOUT_TEXT: Duration = Duration::from_secs(2);
/// A file that changes all the time counts after so long, if it has any text.
const MAX_BUSY: Duration = Duration::from_secs(2);
/// A file that was taken out of its place is kept for so long, and longer while a program has it open.
const KEEP: Duration = Duration::from_secs(120);
/// With more of them than this, the oldest go earlier, until half as many are left: asking which
/// files are open is slow, so it is done for many at once.
const MAX_DISPLACED_BYTES: u64 = 64 * 1024 * 1024;
const MAX_DISPLACED: usize = 1000;
const MIN_KEEP: Duration = Duration::from_secs(5);
/// How often the files that were taken out of their place are looked at.
const SWEEP: Duration = Duration::from_millis(200);
/// Asking which files are open costs more than looking.
const ASK_AGAIN: Duration = Duration::from_secs(10);

/// The last look at a file whose content does not count yet.
#[derive(Debug)]
struct Sighting {
    look: Look,
    /// When it last changed: two looks at the same thing with something else in between are not
    /// one state that lasts.
    changed_ns: i128,
    same_since: Instant,
    busy_since: Instant,
    /// How long it must stay the same.
    wait: Duration,
}

impl Sighting {
    fn counts_at(&self) -> Instant {
        let quiet = self.same_since + self.wait;
        if has_text(&self.look) {
            quiet.min(self.busy_since + MAX_BUSY)
        } else {
            quiet
        }
    }
}

fn has_text(look: &Look) -> bool {
    matches!(look, Look::File { bytes, .. } if !bytes.is_empty())
}

/// Whether what was found counts: see `QUIET` and `MAX_BUSY`. Remembers it otherwise. `had_file`:
/// a missing file is one that went, not one that never was.
fn is_quiet(
    sighting: &mut Option<Sighting>,
    look: &Look,
    changed_ns: i128,
    had_file: bool,
    now: Instant,
) -> bool {
    let new = || Sighting {
        look: copy_of(look),
        changed_ns,
        same_since: now,
        busy_since: now,
        wait: if had_file && !has_text(look) {
            QUIET_WITHOUT_TEXT
        } else {
            QUIET
        },
    };
    let last = sighting.get_or_insert_with(new);
    if last.look != *look || last.changed_ns != changed_ns {
        let busy_since = last.busy_since;
        *last = Sighting {
            busy_since,
            ..new()
        };
    }
    last.counts_at() <= now
}

fn copy_of(look: &Look) -> Look {
    match look {
        Look::Unknown => Look::Unknown,
        Look::Nothing => Look::Nothing,
        Look::File { id, bytes } => Look::File {
            id: *id,
            bytes: bytes.clone(),
        },
        Look::Strange { id } => Look::Strange { id: *id },
    }
}

/// What is known in memory about a file that was taken out of its place.
#[derive(Debug)]
struct Watching {
    displaced: Displaced,
    sighting: Option<Sighting>,
    /// When it had this stamp, it was its base.
    stamp: Option<Stamp>,
    since: Instant,
    ask_after: Instant,
}

impl Watching {
    const fn new(displaced: Displaced, now: Instant) -> Self {
        Self {
            displaced,
            sighting: None,
            stamp: None,
            since: now,
            ask_after: now,
        }
    }
}

#[derive(Debug)]
pub struct Files {
    base_dir: PathBuf,
    store: Store,
    /// As in memory; a file without an entry is `Entry::NEW`.
    entries: HashMap<RelativePath, Entry>,
    displaced: HashMap<u64, Watching>,
    applied: HashMap<String, u64>,
    /// Files whose content does not count yet.
    sightings: HashMap<RelativePath, Option<Sighting>>,
    next_sweep: Option<Instant>,
    // Not saved yet:
    changes: Vec<u8>,
    changed_entries: HashSet<RelativePath>,
    changed_displaced: HashSet<u64>,
    changed_sessions: HashSet<String>,
    /// Directories in which a file was moved that may not be on the disk itself. Nothing is saved
    /// before they are.
    unsynced: HashSet<PathBuf>,
    /// Staged files that nothing needs any more once this is saved.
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
    pub fn open(base_dir: &Path, now: Instant) -> Result<(Self, Vec<u8>)> {
        if sandbox::pin_base_dir(base_dir).is_none() {
            bail!(
                "'{}' cannot be told from another directory",
                base_dir.display()
            );
        }
        let (store, saved) = Store::open(base_dir)?;
        let mut known: HashSet<u64> = saved.displaced.keys().copied().collect();
        known.extend(saved.files.values().filter_map(|entry| match &entry.state {
            State::Intent { staged, .. } => Some(staged.name),
            State::Clean { .. } => None,
        }));
        let mut unknown = sandbox::staged_names(base_dir)?;
        unknown.retain(|name| !known.contains(name));
        if saved.is_new {
            for name in std::mem::take(&mut unknown) {
                let kept = sandbox::keep_staged(base_dir, name)?;
                warn!(
                    "The store of TeamTypeV is new, and a file of the last one was left. It may hold what another program wrote: {}",
                    kept.display()
                );
            }
        }
        let displaced = saved.displaced.into_iter();
        let mut files = Self {
            base_dir: base_dir.to_path_buf(),
            store,
            entries: saved.files,
            displaced: displaced
                .map(|(name, displaced)| (name, Watching::new(displaced, now)))
                .collect(),
            applied: saved.applied,
            sightings: HashMap::new(),
            next_sweep: None,
            changes: vec![],
            changed_entries: HashSet::new(),
            changed_displaced: HashSet::new(),
            changed_sessions: HashSet::new(),
            unsynced: HashSet::new(),
            // Staged by a process that died before it saved what for.
            drops: unknown,
            edits: vec![],
            save_failed: false,
            n_trashed: 0,
        };
        files.drop_unneeded();
        Ok((files, saved.changes))
    }

    /// The files that have a state: with those of the document and those on the disk, all that a
    /// rescan must reconcile.
    pub fn known(&self) -> impl Iterator<Item = &RelativePath> {
        self.entries.keys()
    }

    /// The text of a file up to which the document has everything: the last one written or merged.
    #[cfg(test)]
    pub fn base(&self, path: &RelativePath) -> Option<&Vec<u8>> {
        self.entries.get(path).and_then(base_of)
    }

    /// Whether edit `n` of this editor session is applied already, maybe before a restart. Edits
    /// must come in order, without gaps.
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

    /// When to call `reconcile` again without another cause, also with no paths: something was seen
    /// that does not count yet, or a file that was taken out of its place is watched.
    #[must_use]
    pub fn wake_at(&self) -> Option<Instant> {
        let sightings = self.sightings.values().flatten();
        sightings
            .map(Sighting::counts_at)
            .chain(self.next_sweep)
            .min()
    }

    /// Saves everything that is not saved yet, in one transaction, and waits for the disk; does
    /// nothing if there is nothing. To call before anything leaves the daemon.
    pub fn save(&mut self, doc: &mut Document) -> Result<()> {
        self.changes.extend(doc.save_incremental());
        if self.save_failed
            || !self.changes.is_empty()
            || !self.changed_entries.is_empty()
            || !self.changed_displaced.is_empty()
            || !self.changed_sessions.is_empty()
        {
            self.sync()?;
            let all = self.store.wants_all().then(|| doc.save());
            let changed = Changed {
                changes: all
                    .as_deref()
                    .map_or(Changes::Added(&self.changes), Changes::All),
                files: (self.changed_entries.iter())
                    .map(|path| (path, self.entries.get(path).unwrap_or(&Entry::NEW)))
                    .collect(),
                displaced: (self.changed_displaced.iter())
                    .map(|name| {
                        let watching = self.displaced.get(name);
                        (*name, watching.map(|watching| &watching.displaced))
                    })
                    .collect(),
                applied: (self.changed_sessions.iter())
                    .map(|session| (session.as_str(), self.applied[session]))
                    .collect(),
            };
            self.save_failed = true;
            self.store.save(&changed)?;
            self.save_failed = false;
            self.changes.clear();
            self.changed_entries.clear();
            self.changed_displaced.clear();
            self.changed_sessions.clear();
        }
        self.drop_unneeded();
        Ok(())
    }

    /// Waits until the moves of files are on the disk itself: a save that tells of them, and
    /// outlives them in a power cut, would undo text.
    fn sync(&mut self) -> Result<()> {
        while let Some(directory) = self.unsynced.iter().next().cloned() {
            match sandbox::sync_directory(&self.base_dir, &directory) {
                Ok(()) => {}
                // Deleted since, with what was in it.
                Err(error) if sandbox::is_not_found(&error) => {}
                Err(error) => {
                    return Err(error.context(format!("Could not save '{}'", directory.display())));
                }
            }
            self.unsynced.remove(&directory);
        }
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
        now: Instant,
        paths: impl IntoIterator<Item = RelativePath>,
        joining: bool,
    ) -> Result<()> {
        if self.save_failed || !self.unsynced.is_empty() {
            // Before anything more is staged.
            self.save(doc)?;
            self.sync()?;
        }
        let mut result = Ok(());
        let mut paths: VecDeque<RelativePath> = paths.into_iter().collect();
        paths.extend(self.sightings.keys().cloned());
        if self.next_sweep.is_none_or(|at| at <= now) {
            self.sweep(doc, now, &mut paths);
        }
        let mut done = HashSet::new();
        let mut staged = vec![];
        while let Some(path) = paths.pop_front() {
            if !done.insert(path.clone()) {
                continue;
            }
            match self.prepare(doc, now, &path, joining, &mut paths) {
                Ok(true) => staged.push(path),
                Ok(false) => {}
                Err(error) => result = Err(error.context(format!("Shared file {path}"))),
            }
        }
        self.save(doc)?;
        for path in staged {
            if let Err(error) = self.exchange(&path, now) {
                result = Err(error.context(format!("Could not write shared file {path}")));
            }
        }
        self.sync()?;
        result
    }

    /// Looks at the files that were taken out of their place: another program may still write them.
    fn sweep(&mut self, doc: &mut Document, now: Instant, changed: &mut VecDeque<RelativePath>) {
        let leaving = self.may_go(now);
        let mut names: Vec<u64> = self.displaced.keys().copied().collect();
        names.sort_unstable_by_key(|name| self.displaced[name].since);
        for name in names {
            let Some(mut watching) = self.displaced.remove(&name) else {
                continue;
            };
            let may_go = leaving.contains(&name);
            let stamp = sandbox::stamp_of_staged(&self.base_dir, name);
            if !may_go && stamp.is_some() && stamp == watching.stamp {
                self.displaced.insert(name, watching);
                continue;
            }
            let look = sandbox::look_staged(&self.base_dir, name);
            let base = &watching.displaced.base;
            let is_base =
                matches!((&look, base), (Look::File { bytes, .. }, Some(base)) if bytes == base);
            let quiet = if is_base {
                watching.sighting = None;
                false
            } else {
                is_quiet(
                    &mut watching.sighting,
                    &look,
                    stamp.map_or(0, |stamp| stamp.3),
                    true,
                    now,
                )
            };
            // A write in the same tick of the clock would leave the same stamp.
            watching.stamp = stamp.filter(|stamp| is_base && is_past(stamp));
            match watch(base, look, quiet, may_go) {
                Watched::Keep | Watched::Wait => {}
                Watched::Changed(merge) => {
                    let base = merge.outside.clone();
                    watching.displaced.base = base;
                    watching.sighting = None;
                    watching.since = now;
                    let path = watching.displaced.path.clone();
                    self.changed_displaced.insert(name);
                    self.take_in(doc, &path, merge, changed);
                    changed.push_back(path);
                }
                Watched::Forget => {
                    self.changed_displaced.insert(name);
                    self.drops.push(name);
                    continue;
                }
            }
            self.displaced.insert(name, watching);
        }
        self.next_sweep = (!self.displaced.is_empty()).then(|| now + SWEEP);
    }

    /// The files that were kept for long enough and that no program has open to write.
    fn may_go(&mut self, now: Instant) -> HashSet<u64> {
        let size = |watching: &Watching| {
            let bytes = watching.displaced.base.as_ref();
            bytes.map_or(0, |bytes| bytes.len() as u64)
        };
        let n_bytes: u64 = self.displaced.values().map(size).sum();
        let is_full = self.displaced.len() > MAX_DISPLACED || n_bytes > MAX_DISPLACED_BYTES;
        let mut newest_first: Vec<_> = self.displaced.iter_mut().collect();
        newest_first.sort_unstable_by_key(|(_, watching)| std::cmp::Reverse(watching.since));
        let (mut due, mut n_newer_bytes) = (vec![], 0);
        for (n, (name, watching)) in newest_first.into_iter().enumerate() {
            n_newer_bytes += size(watching);
            let is_too_many = n >= MAX_DISPLACED / 2 || n_newer_bytes > MAX_DISPLACED_BYTES / 2;
            let keep = if is_full && is_too_many {
                MIN_KEEP
            } else {
                KEEP
            };
            if now.duration_since(watching.since) >= keep && watching.ask_after <= now {
                watching.ask_after = now + ASK_AGAIN;
                due.push(*name);
            }
        }
        if due.is_empty() {
            return HashSet::new();
        }
        let open = sandbox::staged_open_to_write(&self.base_dir, &due);
        due.into_iter()
            .filter(|name| !open.contains(name))
            .collect()
    }

    fn exchange(&mut self, path: &RelativePath, now: Instant) -> Result<()> {
        let Some(State::Intent { base, new, staged }) =
            self.entries.get(path).map(|entry| &entry.state)
        else {
            return Ok(());
        };
        let place = self.base_dir.join(path);
        let how = match (base, new) {
            (_, None) => Move::Remove,
            // Only where there never was a file: one that is gone for a moment comes back.
            (None, Some(_)) => Move::Create,
            (Some(_), Some(_)) => Move::Exchange,
        };
        let name = staged.name;
        self.unsynced.extend(place.parent().map(Path::to_path_buf));
        self.unsynced
            .insert(self.base_dir.join(sandbox::STAGED_DIR));
        if sandbox::exchange_staged(&self.base_dir, name, &place, how)? {
            self.advance(path, Event::Exchanged, now);
        }
        Ok(())
    }

    /// Takes steps until nothing is left to do now (`false`) or only the exchange is (`true`).
    fn prepare(
        &mut self,
        doc: &mut Document,
        now: Instant,
        path: &RelativePath,
        joining: bool,
        more: &mut VecDeque<RelativePath>,
    ) -> Result<bool> {
        const MAX_STEPS: usize = 8;
        let place = self.base_dir.join(path);
        for _ in 0..MAX_STEPS {
            let entry = self.entries.get(path).unwrap_or(&Entry::NEW);
            let (look, at) = sandbox::look(&self.base_dir, &place);
            let elsewhere = at.is_elsewhere;
            if matches!(look, Look::Unknown | Look::Strange { .. }) {
                bail!("cannot tell what is there");
            }
            let is_missing = look == Look::Nothing;
            if is_missing && elsewhere != entry.elsewhere && base_of(entry).is_some() {
                bail!("the disk it was on is not there");
            }
            let id = match look {
                Look::File { id, .. } => id,
                _ => 0,
            };
            // Then it needs no wait.
            let is_base = match (&look, base_of(entry)) {
                (Look::File { bytes, .. }, Some(base)) => bytes == base,
                (Look::Nothing, None) => !doc.file_exists(path),
                _ => false,
            };
            let intent = match &entry.state {
                State::Intent { staged, .. } => Some(*staged),
                State::Clean { .. } => None,
            };
            let quiet = if is_base && intent.is_none() {
                self.sightings.remove(path);
                false
            } else {
                let sighting = self.sightings.entry(path.clone()).or_default();
                is_quiet(
                    sighting,
                    &look,
                    at.changed_ns,
                    base_of(entry).is_some(),
                    now,
                )
            };
            let event = if let Some(staged) = intent {
                let stage = sandbox::look_staged(&self.base_dir, staged.name);
                if stage == Look::Unknown {
                    bail!("cannot tell what is staged for it");
                }
                Event::Both {
                    stage,
                    place: look,
                    quiet,
                }
            } else {
                Event::Place {
                    look,
                    quiet,
                    shared: shared(doc, path),
                    joining,
                }
            };
            let was_unsettled = intent.is_some();
            let (merge, unsure, act) = self.advance(path, event, now);
            if act == Act::Wait {
                return Ok(false);
            }
            self.sightings.remove(path);
            if let Some(entry) = self.entries.get_mut(path)
                && !is_missing
                && entry.elsewhere != elsewhere
            {
                entry.elsewhere = elsewhere;
                self.changed_entries.insert(path.clone());
            }
            if unsure && let Some(staged) = intent {
                self.keep_versions(doc, path, staged.name, more);
            }
            let merged = merge.is_some();
            if let Some(merge) = merge {
                self.take_in(doc, path, merge, more);
            }
            match act {
                Act::Nothing if merged || was_unsettled => {}
                Act::Nothing => return Ok(false),
                Act::SetAside => self.set_aside(doc, path)?,
                Act::Stage { new } => {
                    let name = rand::rng().random();
                    let id = match &new {
                        Some(bytes) => sandbox::stage(&self.base_dir, name, bytes, &place)?,
                        None => id,
                    };
                    self.unsynced
                        .insert(self.base_dir.join(sandbox::STAGED_DIR));
                    let staged = Staged { name, id };
                    self.advance(path, Event::Staged { new, staged }, now);
                    return Ok(true);
                }
                Act::Wait | Act::Exchange | Act::Watch { .. } => {}
            }
        }
        bail!("another program keeps changing it")
    }

    /// Takes one step in memory, and starts to watch what was taken out of its place.
    fn advance(
        &mut self,
        path: &RelativePath,
        event: Event,
        now: Instant,
    ) -> (Option<Merge>, bool, Act) {
        let Entry { state, elsewhere } = self.entries.remove(path).unwrap_or(Entry::NEW);
        let is_look = matches!(event, Event::Place { .. });
        let step = step(state, event);
        if !is_look && step.act != Act::Wait || step.merge.is_some() {
            self.changed_entries.insert(path.clone());
        }
        if step.state != (State::Clean { base: None }) {
            let entry = Entry {
                state: step.state,
                elsewhere,
            };
            self.entries.insert(path.clone(), entry);
        }
        let act = if let Act::Watch { name, base } = step.act {
            let displaced = Displaced {
                path: path.clone(),
                base,
            };
            self.displaced.insert(name, Watching::new(displaced, now));
            self.changed_displaced.insert(name);
            self.next_sweep.get_or_insert(now + SWEEP);
            Act::Nothing
        } else {
            step.act
        };
        (step.merge, step.unsure, act)
    }

    /// Merges an outside change into the document in memory.
    fn take_in(
        &mut self,
        doc: &mut Document,
        path: &RelativePath,
        outside: Merge,
        more: &mut VecDeque<RelativePath>,
    ) {
        let Merged { content, copy } = merge(outside, shared(doc, path));
        if let Some(copy) = copy {
            self.add_copy(doc, path, copy, more);
        }
        self.keep_text_before_loss(doc, path, content.as_deref());
        if let Some(delta) = put(doc, path, content) {
            self.edits.push(FileTextDelta {
                file_path: path.clone(),
                delta,
            });
        }
    }

    /// `Step::unsure`: what is in the place of the file, and what was staged or displaced, get
    /// files of their own, unless the document has the same text.
    fn keep_versions(
        &self,
        doc: &mut Document,
        path: &RelativePath,
        staged: u64,
        more: &mut VecDeque<RelativePath>,
    ) {
        let placed = self.entries.get(path).and_then(base_of);
        let staged = self
            .displaced
            .get(&staged)
            .and_then(|it| it.displaced.base.as_ref());
        let versions: Vec<_> = placed.into_iter().chain(staged).cloned().collect();
        for version in versions {
            if !version.is_empty() && shared(doc, path).as_ref() != Some(&version) {
                self.add_copy(doc, path, version, more);
            }
        }
        warn!(
            "TeamTypeV was stopped while it wrote {path}, and it cannot be told which text came after which. Every version has a file of its own next to it."
        );
    }

    fn add_copy(
        &self,
        doc: &mut Document,
        path: &RelativePath,
        content: Vec<u8>,
        more: &mut VecDeque<RelativePath>,
    ) {
        let name = free_copy_names(&self.base_dir, doc, path)
            .next()
            .expect("the names never end");
        put(doc, &name, Some(content));
        more.push_back(name);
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
        for copy in free_copy_names(&self.base_dir, doc, path) {
            let from = self.base_dir.join(path);
            if sandbox::rename_to_free_name(&self.base_dir, &from, &self.base_dir.join(&copy))? {
                warn!(
                    "Your {path} differs from the shared one, which takes its place. Yours is kept as {copy}."
                );
                break;
            }
        }
        Ok(())
    }
}

const fn base_of(entry: &Entry) -> Option<&Vec<u8>> {
    match &entry.state {
        State::Clean { base } | State::Intent { base, .. } => base.as_ref(),
    }
}

/// Whether the last change is so long ago that the next one gets another stamp.
fn is_past((.., changed_ns): &Stamp) -> bool {
    const TICK_NS: i128 = 50_000_000;
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH);
    now.is_ok_and(|now| now.as_nanos().cast_signed() - changed_ns > TICK_NS)
}

/// Names for a copy of the file that neither the document nor the disk has.
fn free_copy_names(
    base_dir: &Path,
    doc: &Document,
    path: &RelativePath,
) -> impl Iterator<Item = RelativePath> {
    (1..).map(|n| doc.conflict_copy(path, n)).filter(|copy| {
        !doc.file_exists(copy)
            && !matches!(
                sandbox::look(base_dir, &base_dir.join(copy)).0,
                Look::File { .. } | Look::Strange { .. }
            )
    })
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
/// base. Text that either side typed stays; what both typed at the same place is there once. If one side deleted the file and the other changed it,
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
        let delta = |to| TextDelta::from(checked_diff(base, to));
        let (mut ours, mut theirs) = (delta(shared), delta(outside));
        drop_beginnings(&mut theirs, &ours);
        drop_beginnings(&mut ours, &theirs);
        let shared = ours.apply_to(base).expect("made from the base");
        let (_, change) = operational_transform::OperationSeq::from(ours)
            .transform(&theirs.into())
            .expect("both are made from the same base");
        let text = TextDelta::from(change)
            .apply_to(&shared)
            .expect("the transformed change fits the shared text");
        only(Some(text.into_bytes()))
    } else {
        Merged {
            content: Some(outside.clone()),
            copy: Some(shared.clone()),
        }
    }
}

/// Drops from `delta` each insertion that is the beginning of what `other` inserts at the same place
/// of the base, up to a last line break. The two are one change, which one side has further: Git
/// brought a peer's line, and the peer typed on. (Two people who type the same there at the same
/// time get it once.)
fn drop_beginnings(delta: &mut TextDelta, other: &TextDelta) {
    let insertions = |delta: &TextDelta| {
        let mut at = 0;
        let mut insertions = HashMap::new();
        for op in &delta.0 {
            match op {
                TextOp::Retain(n) | TextOp::Delete(n) => at += n,
                TextOp::Insert(text) => drop(insertions.insert(at, text.clone())),
            }
        }
        insertions
    };
    let other = insertions(other);
    let mut at = 0;
    delta.0.retain(|op| match op {
        TextOp::Retain(n) | TextOp::Delete(n) => {
            at += n;
            true
        }
        TextOp::Insert(text) => {
            let line = text.strip_suffix('\n').filter(|line| !line.is_empty());
            let start = line.unwrap_or(text);
            !other.get(&at).is_some_and(|whole| whole.starts_with(start))
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::document::Content as Shared;
    use crate::sandbox::fault;
    use rand::{SeedableRng, rngs::StdRng};
    use std::cell::RefCell;
    use std::fs::{self, File};
    use std::io::Write;
    use std::os::unix::fs::PermissionsExt;
    use std::rc::Rc;

    #[expect(clippy::unnecessary_wraps)]
    fn text(text: &str) -> Content {
        Some(text.as_bytes().to_vec())
    }

    struct Folder {
        root: tempfile::TempDir,
        doc: Document,
        /// `None` between a kill and a start.
        files: Option<Files>,
        path: RelativePath,
        now: Instant,
    }

    impl Folder {
        fn new() -> Self {
            let root = tempfile::tempdir().expect("a folder");
            fs::create_dir(root.path().join("s")).expect("a folder");
            let now = Instant::now();
            let (files, _) = Files::open(&root.path().join("s"), now).expect("opens");
            Self {
                root,
                doc: Document::default(),
                files: Some(files),
                path: RelativePath::new("f"),
                now,
            }
        }

        /// The document and the disk have this text.
        fn with(text: &str) -> Self {
            let mut folder = Self::new();
            fs::write(folder.file(), text).expect("written");
            folder.settle();
            folder
        }

        fn dir(&self) -> PathBuf {
            self.root.path().join("s")
        }

        fn file(&self) -> PathBuf {
            self.dir().join(&self.path)
        }

        fn files(&mut self) -> &mut Files {
            self.files.as_mut().expect("runs")
        }

        fn reconcile(&mut self, joining: bool) -> Result<()> {
            let files = self.files.as_mut().expect("runs");
            files.reconcile(&mut self.doc, self.now, [self.path.clone()], joining)
        }

        /// As far as right before the exchange.
        fn stage(&mut self) {
            let files = self.files.as_mut().expect("runs");
            let more = &mut VecDeque::new();
            let is_staged = files.prepare(&mut self.doc, self.now, &self.path, false, more);
            assert!(is_staged.expect("works"));
            files.save(&mut self.doc).expect("works");
        }

        /// Lets pass what the daemon waits for.
        fn settle(&mut self) {
            for _ in 0..5 {
                self.now += QUIET_WITHOUT_TEXT;
                self.reconcile(false).expect("works");
            }
        }

        fn restart(&mut self) {
            self.files = None;
            let (files, saved) = Files::open(&self.dir(), self.now).expect("opens");
            self.files = Some(files);
            self.doc = Document::load(&saved);
        }

        fn shares(&mut self, text: &str) {
            self.doc.update_text(text, &self.path);
        }

        fn shared(&self) -> Option<&Shared> {
            self.doc.current_file_content(&self.path)
        }

        fn on_disk(&self) -> Option<String> {
            fs::read_to_string(self.file()).ok()
        }

        /// The document and the disk have this text, and there is no other file.
        fn assert_has(&self, text: &str, when: &str) {
            assert_eq!(self.shared(), Some(&Shared::String(text.into())), "{when}");
            assert_eq!(self.on_disk().as_deref(), Some(text), "{when}");
            assert_eq!(self.doc.files().len(), 1, "{when}");
        }

        /// Another program does this at the `n`th access of the disk from now.
        fn arm(&self, n: usize, action: impl FnOnce() + 'static) {
            fault::arm_at_any_point(&self.dir(), n, fault::Action::Outside(Box::new(action)));
        }

        /// The files whose exchange or deletion is not over.
        fn staged(&self) -> Vec<PathBuf> {
            let names = sandbox::staged_names(&self.dir()).expect("readable");
            let dir = self.dir().join(sandbox::STAGED_DIR);
            names
                .iter()
                .map(|name| dir.join(format!("{name:016x}")))
                .collect()
        }

        fn lost(&self) -> Vec<PathBuf> {
            fs::read_dir(self.dir().join(".teamtypev"))
                .expect("readable")
                .map(|entry| entry.expect("readable").path())
                .filter(|path| path.to_string_lossy().contains("/lost-"))
                .collect()
        }
    }

    /// Calls it with 0, 1, ... until it says that the fault did not go off.
    fn at_every_access(mut run: impl FnMut(usize) -> bool) {
        let n = (0..200).take_while(|n| run(*n)).count();
        assert!((1..200).contains(&n), "{n} accesses");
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
            // Both made the same change, and one of them went on.
            (text("a"), text("ab"), text("ab"), same(text("ab"))),
            (text("a"), text("ab"), text("abc"), same(text("abc"))),
            (text("a"), text("abc"), text("ab"), same(text("abc"))),
            (
                text("foo\n"),
                text("bar\n"),
                text("bar\nx\n"),
                same(text("bar\nx\n")),
            ),
            (
                text("a\n"),
                text("a\nb\n"),
                text("a\nb c\n"),
                same(text("a\nb c\n")),
            ),
            (
                text("a\n"),
                text("a\nb c\n"),
                text("a\nb\n"),
                same(text("a\nb c\n")),
            ),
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

    /// Against a model that knows nothing of diffs: every character is another one, so what must
    /// be there follows from who typed and deleted what.
    #[test]
    fn a_merge_keeps_every_character_once_and_in_order() {
        let mut rng = StdRng::seed_from_u64(1);
        for round in 0..20_000 {
            let base: Vec<char> = ('a'..='h').take(rng.random_range(0..=8)).collect();
            let mut ours: Vec<char> = ('A'..='Z').collect();
            let mut theirs: Vec<char> = ('0'..='9').collect();
            // For each place: what both type there, in the same order, and then each alone.
            let mut common: Vec<char> = "äöüßéèêëáàâ".chars().collect();
            let (mut outside, mut shared) = (String::new(), String::new());
            let mut take = |from: &mut Vec<char>, one_in: u32| -> String {
                let n = if rng.random_ratio(1, one_in) {
                    rng.random_range(1..=2)
                } else {
                    0
                };
                from.drain(..n.min(from.len())).collect()
            };
            let (mut n_deleted, mut inserted) = ((vec![], vec![]), String::new());
            let both: Vec<String> = base.iter().map(|_| take(&mut common, 6)).collect();
            for at in 0..=base.len() {
                let next = both.get(at + 1).is_some_and(|both| !both.is_empty());
                let both = both.get(at).map_or("", |both| both);
                // Only one of them goes on after what both typed.
                let (a, b) = (take(&mut ours, 4), take(&mut theirs, 4));
                let b = if both.is_empty() || a.is_empty() {
                    b
                } else {
                    String::new()
                };
                shared.extend([both, &*a]);
                outside.extend([both, &*b]);
                inserted.extend([both, &*a, &*b]);
                if let Some(c) = base.get(at) {
                    // Next to a deletion it is not one place any more: not both there.
                    let may_delete = both.is_empty() && !next;
                    for (text, deleted) in [
                        (&mut shared, &mut n_deleted.0),
                        (&mut outside, &mut n_deleted.1),
                    ] {
                        if may_delete && take(&mut vec!['x'], 6) == "x" {
                            deleted.push(*c);
                        } else {
                            text.push(*c);
                        }
                    }
                }
            }
            let base: String = base.into_iter().collect();
            let label = format!("{round}: {base:?} to {outside:?} outside and {shared:?} here");
            let change = Merge {
                base: text(&base),
                outside: text(&outside),
            };
            let Merged { content, copy } = merge(change, text(&shared));
            assert_eq!(copy, None);
            let merged = String::from_utf8(content.expect("text")).expect("text");
            let is_kept = |c: char| !n_deleted.0.contains(&c) && !n_deleted.1.contains(&c);
            for c in base.chars() {
                assert_eq!(
                    merged.matches(c).count(),
                    usize::from(is_kept(c)),
                    "{label}: {merged:?}"
                );
            }
            for c in inserted.chars() {
                assert_eq!(merged.matches(c).count(), 1, "{label}: {merged:?}");
            }
            // Next to a deletion, the order of what the two typed is not defined.
            if !n_deleted.0.is_empty() || !n_deleted.1.is_empty() {
                continue;
            }
            for side in [&shared, &outside] {
                let theirs: String = side.chars().filter(|c| is_kept(*c)).collect();
                let kept: String = merged.chars().filter(|c| side.contains(*c)).collect();
                assert_eq!(theirs, kept, "{label}: {merged:?}");
            }
        }
    }

    /// Vim with a backup renames the file away and makes it again. Whenever the daemon looks in
    /// between, with something to write or not, the text is there once.
    #[test]
    fn a_file_renamed_away_and_made_again() {
        for peer in ["hello\n", "hello\npeer\n"] {
            at_every_access(|n| {
                let mut folder = Folder::with("hello\n");
                folder.shares(peer);
                fs::rename(folder.file(), folder.root.path().join("f~")).expect("renamed");
                let file = folder.file();
                folder.arm(n, move || fs::write(file, "hello\nvim\n").expect("written"));
                folder.reconcile(false).expect("works");
                let fired = fault::disarm();
                if !fired {
                    assert_eq!(
                        folder.shared(),
                        Some(&Shared::String(peer.into())),
                        "untouched"
                    );
                    fs::write(folder.file(), "hello\nvim\n").expect("written");
                }
                folder.settle();
                let merged = if peer == "hello\n" {
                    "hello\nvim\n"
                } else {
                    "hello\npeer\nvim\n"
                };
                folder.assert_has(merged, &format!("access {n}"));
                fired
            });
        }
    }

    /// Neovim with a backup waits for a slow disk before it makes the file again.
    #[test]
    fn a_file_renamed_away_for_long() {
        let mut folder = Folder::with("hello\n");
        folder.shares("hello\npeer\n");
        fs::rename(folder.file(), folder.root.path().join("f~")).expect("renamed");
        for _ in 0..9 {
            folder.now += QUIET;
            folder.reconcile(false).expect("works");
        }
        fs::write(folder.file(), "hello\nvim\n").expect("written");
        folder.settle();
        folder.assert_has("hello\npeer\nvim\n", "once");
    }

    /// A program empties the file at any access of the disk, and writes it later.
    #[test]
    fn a_file_emptied_and_written() {
        at_every_access(|n| {
            let mut folder = Folder::with("text\n");
            folder.shares("text\npeer\n");
            let program = Rc::new(RefCell::new(None));
            let (file, opened) = (folder.file(), Rc::clone(&program));
            folder.arm(n, move || {
                let old = fs::read_to_string(&file).expect("there");
                *opened.borrow_mut() = Some((File::create(file).expect("emptied"), old));
            });
            folder.reconcile(false).expect("works");
            let fired = fault::disarm();
            // The daemon goes on for a moment.
            folder.now += QUIET / 4;
            folder.reconcile(false).expect("works");
            if let Some((mut handle, old)) = program.borrow_mut().take() {
                handle
                    .write_all(format!("{old}user\n").as_bytes())
                    .expect("written");
                drop(handle);
                folder.settle();
                let has = folder.on_disk().expect("there");
                assert!(
                    ["text\npeer\nuser\n", "text\nuser\npeer\n"].contains(&&*has),
                    "access {n}: {has:?}"
                );
                folder.assert_has(&has, &format!("access {n}"));
            }
            fired
        });
    }

    /// `program >> file` keeps the file open, however often the daemon exchanges it.
    #[test]
    fn a_program_that_appends_for_long() {
        let mut folder = Folder::with("log\n");
        let mut log = File::options()
            .append(true)
            .open(folder.file())
            .expect("opened");
        folder.shares("peer\nlog\n");
        folder.reconcile(false).expect("works");
        for n in 0..5 {
            // Longer than the daemon keeps files that nobody has open.
            folder.now += 2 * KEEP;
            folder.reconcile(false).expect("works");
            writeln!(log, "{n}").expect("written");
            folder.settle();
        }
        folder.assert_has("peer\nlog\n0\n1\n2\n3\n4\n", "all of it");
        drop(log);
        folder.now += 2 * KEEP;
        folder.settle();
        assert_eq!(folder.staged(), Vec::<PathBuf>::new());
    }

    /// Whenever the late write comes, also right before the deletion, it is merged.
    #[test]
    fn a_late_write_at_any_access() {
        at_every_access(|n| {
            let mut folder = Folder::with("x\n");
            let mut handle = File::options()
                .append(true)
                .open(folder.file())
                .expect("opened");
            folder.shares("peer\nx\n");
            folder.reconcile(false).expect("works");
            folder.now += KEEP;
            folder.arm(n, move || handle.write_all(b"user\n").expect("written"));
            folder.reconcile(false).expect("works");
            let fired = fault::disarm();
            for _ in 0..3 {
                folder.now += KEEP;
                folder.settle();
            }
            if fired {
                folder.assert_has("peer\nx\nuser\n", &format!("access {n}"));
            }
            assert_eq!(folder.staged(), Vec::<PathBuf>::new());
            fired
        });
    }

    #[test]
    fn a_character_half_written() {
        let mut folder = Folder::with("一二\n");
        folder.shares("peer\n一二\n");
        let new = "一二三四\n".as_bytes();
        fs::write(folder.file(), &new[..7]).expect("written");
        folder.reconcile(false).expect("works");
        fs::write(folder.file(), new).expect("written");
        folder.settle();
        folder.assert_has("peer\n一二三四\n", "once whole");
    }

    /// A slow writer that never rests is merged all the same, and so is what comes after.
    #[test]
    fn a_file_that_never_rests() {
        let mut folder = Folder::with("log\n");
        let mut log = File::options()
            .append(true)
            .open(folder.file())
            .expect("opened");
        folder.shares("peer\nlog\n");
        for _ in 0..100 {
            log.write_all(b"x").expect("written");
            folder.now += QUIET / 2;
            folder.reconcile(false).expect("works");
        }
        let on_the_way = folder.on_disk().expect("there");
        assert!(on_the_way.starts_with("peer\nlog\nx"), "{on_the_way:?}");
        folder.settle();
        folder.assert_has(&format!("peer\nlog\n{}", "x".repeat(100)), "in the end");
    }

    /// The staged file is gone, or has another identity, after a kill before or after the exchange.
    /// Nothing typed is undone or doubled, also if the peer typed on.
    #[test]
    fn staged_files_that_are_not_what_they_were() {
        for exchanged in [false, true] {
            for gone in [false, true] {
                for more in [false, true] {
                    let when = format!("exchanged {exchanged}, gone {gone}, more {more}");
                    let mut folder = Folder::with("base\n");
                    folder.now += 2 * KEEP;
                    folder.settle();
                    folder.shares("base\npeer\n");
                    if exchanged {
                        folder.reconcile(false).expect("works");
                    } else {
                        folder.stage();
                    }
                    if more {
                        folder.shares("base\npeer more\n");
                    }
                    // Only the document is saved, not that the exchange happened.
                    let entry = folder.files().changed_entries.drain().count();
                    assert_eq!(entry, usize::from(exchanged));
                    folder.files().changed_displaced.clear();
                    let files = folder.files.as_mut().expect("runs");
                    files.save(&mut folder.doc).expect("works");
                    folder.files = None;
                    assert_eq!(folder.staged().len(), 1, "{when}");
                    for staged in folder.staged() {
                        let copy = folder.root.path().join("copy");
                        fs::copy(&staged, &copy).expect("copied");
                        fs::remove_file(&staged).expect("removed");
                        if !gone {
                            fs::rename(copy, staged).expect("renamed");
                        }
                    }
                    folder.restart();
                    folder.settle();
                    let text = if more {
                        "base\npeer more\n"
                    } else {
                        "base\npeer\n"
                    };
                    folder.assert_has(text, &when);
                }
            }
        }
    }

    /// Nothing tells whether the exchange happened: every version is kept, and nothing undone.
    #[test]
    fn when_nothing_tells_every_version_is_kept() {
        let mut folder = Folder::with("base\n");
        folder.now += 2 * KEEP;
        folder.settle();
        folder.shares("base\npeer\n");
        folder.stage();
        folder.files = None;
        for (file, text) in [
            (folder.staged().remove(0), "base\nother\n"),
            (folder.file(), "base\nuser\n"),
        ] {
            let new = folder.root.path().join("new");
            fs::write(&new, text).expect("written");
            fs::rename(new, file).expect("renamed");
        }
        folder.restart();
        folder.settle();
        assert_eq!(folder.on_disk().as_deref(), Some("base\npeer\n"));
        assert_eq!(
            folder.shared(),
            Some(&Shared::String("base\npeer\n".into()))
        );
        for (n, text) in [(1, "base\nuser\n"), (2, "base\nother\n")] {
            let copy = folder.dir().join(folder.doc.conflict_copy(&folder.path, n));
            assert_eq!(fs::read_to_string(copy).expect("kept"), text);
        }
    }

    /// Somebody replaces the staged files' text, as `sed -i` over every file does.
    #[test]
    fn a_replacement_in_every_file() {
        let mut folder = Folder::with("foo\n");
        folder.shares("foo\npeer\n");
        folder.reconcile(false).expect("works");
        for file in folder.staged().into_iter().chain([folder.file()]) {
            let new = fs::read_to_string(&file)
                .expect("there")
                .replace("foo", "bar");
            fs::write(folder.root.path().join("sed"), new).expect("written");
            fs::rename(folder.root.path().join("sed"), file).expect("renamed");
        }
        folder.shares("foo\npeer more\n");
        folder.settle();
        folder.assert_has("bar\npeer more\n", "replaced once");
    }

    /// The store was damaged and removed: what was left may be the only copy of something.
    #[test]
    fn a_new_store_keeps_what_the_last_one_left() {
        let mut folder = Folder::with("base\n");
        folder.shares("base\npeer\n");
        folder.reconcile(false).expect("works");
        folder.files = None;
        for name in ["store", "store-wal", "store-shm"] {
            let _ = fs::remove_file(folder.dir().join(sandbox::STORE_DIR).join(name));
        }
        folder.restart();
        assert_eq!(folder.staged(), Vec::<PathBuf>::new());
        let kept = folder.lost();
        assert_eq!(kept.len(), 1);
        assert_eq!(fs::read_to_string(&kept[0]).expect("kept"), "base\n");
    }

    /// While nothing can be saved, retries do not fill the disk.
    #[test]
    fn failed_saves_leave_one_staged_file() {
        let mut folder = Folder::with("x\n");
        folder.now += 2 * KEEP;
        folder.settle();
        let store = folder.dir().join(sandbox::STORE_DIR).join("store");
        fs::rename(&store, folder.root.path().join("store")).expect("moved");
        folder.shares("x\ny\n");
        for _ in 0..5 {
            folder.now += QUIET;
            folder.reconcile(false).expect_err("no store");
        }
        assert!(folder.staged().len() <= 1);
        fs::rename(folder.root.path().join("store"), &store).expect("moved back");
        folder.settle();
        folder.assert_has("x\ny\n", "goes on");
    }

    /// A directory that cannot be synced: the exchange is not saved as done until it can.
    #[test]
    fn a_failed_sync_is_not_forgotten() {
        let mut folder = Folder::with("x\n");
        folder.shares("x\ny\n");
        folder.reconcile(false).expect("works");
        let elsewhere = folder.dir().join("no directory");
        fs::write(&elsewhere, "").expect("written");
        folder.files().unsynced.insert(elsewhere.clone());
        for _ in 0..2 {
            folder.reconcile(false).expect_err("cannot sync");
            let files = folder.files.as_mut().expect("runs");
            files.save(&mut folder.doc).expect_err("cannot sync");
        }
        fs::remove_file(elsewhere).expect("removed");
        folder.settle();
        assert!(folder.files().changed_entries.is_empty());
    }

    /// A first join: the shared file takes its place, and the user's own is kept next to it, also
    /// if the name for it is taken at the last moment.
    #[test]
    fn a_joiners_own_file_is_set_aside() {
        at_every_access(|n| {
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
            folder.now += QUIET;
            let copies =
                [1, 2].map(|n| folder.dir().join(folder.doc.conflict_copy(&folder.path, n)));
            let taken = copies[0].clone();
            folder.arm(n, move || {
                if !taken.exists() {
                    fs::write(taken, "another").expect("written");
                }
            });
            folder.reconcile(true).expect("works");
            let fired = fault::disarm();
            folder.now += QUIET;
            folder.reconcile(true).expect("works");
            assert_eq!(folder.on_disk().as_deref(), Some("theirs"), "access {n}");
            assert_eq!(folder.shared(), Some(&Shared::String("theirs".into())));
            let has = copies.map(|copy| fs::read_to_string(copy).ok());
            assert!(has.contains(&Some("mine".into())), "access {n}: {has:?}");
            fired
        });
    }

    /// A folder that is moved away, and its empty mount point, delete nothing for anyone.
    #[test]
    fn a_missing_or_replaced_folder_deletes_nothing() {
        for replaced in [false, true] {
            let mut folder = Folder::with("text");
            let base = folder.dir();
            fs::rename(&base, folder.root.path().join("moved")).expect("moved");
            if replaced {
                fs::create_dir(&base).expect("another folder");
            }
            folder.shares("text2");
            for _ in 0..3 {
                folder.now += QUIET_WITHOUT_TEXT;
                folder.reconcile(false).expect_err("the folder is gone");
            }
            assert_eq!(folder.shared(), Some(&Shared::String("text2".into())));
            assert_eq!(base.exists(), replaced);
            assert!(!replaced || fs::read_dir(&base).expect("read").next().is_none());
        }
    }

    /// A disk below the shared folder that is taken away deletes nothing. (Which disk a file was on
    /// is changed here in the store, as a test cannot mount.)
    #[test]
    fn a_missing_disk_below_deletes_nothing() {
        let mut folder = Folder::with("text");
        let path = folder.path.clone();
        folder
            .files()
            .entries
            .get_mut(&path)
            .expect("known")
            .elsewhere = true;
        fs::remove_file(folder.file()).expect("removed");
        for _ in 0..3 {
            folder.now += QUIET_WITHOUT_TEXT;
            folder.reconcile(false).expect_err("its disk is gone");
        }
        assert_eq!(folder.shared(), Some(&Shared::String("text".into())));
    }

    /// `rm -r .teamtypev` while the daemon runs: nothing is written to a store that is gone.
    #[test]
    fn a_deleted_store_stops_every_write() {
        let mut folder = Folder::with("one");
        fs::remove_dir_all(folder.dir().join(".teamtypev")).expect("removed");
        folder.shares("one two");
        folder.reconcile(false).expect_err("no store");
        let files = folder.files.as_mut().expect("runs");
        files.take_edits(&mut folder.doc).expect_err("no store");
        assert_eq!(folder.on_disk().as_deref(), Some("one"));
        assert_eq!(folder.shared(), Some(&Shared::String("one two".into())));
    }

    /// What is no readable file is neither read as a deletion, nor written over, nor deleted.
    #[test]
    fn strange_things_stay() {
        let mut folder = Folder::with("one");
        fs::remove_file(folder.file()).expect("removed");
        fs::create_dir(folder.file()).expect("a directory");
        folder.shares("one two");
        for _ in 0..3 {
            folder.now += QUIET_WITHOUT_TEXT;
            folder.reconcile(false).expect_err("a directory is there");
        }
        assert_eq!(folder.shared(), Some(&Shared::String("one two".into())));
        // It came there right before the exchange.
        let mut folder = Folder::with("one");
        folder.shares("one two");
        folder.reconcile(false).expect("works");
        let staged = folder.staged().pop().expect("one");
        fs::remove_file(&staged).expect("removed");
        std::os::unix::fs::symlink("/elsewhere", &staged).expect("a link");
        folder.now += KEEP;
        folder.settle();
        folder.assert_has("one two", "written");
        assert!(folder.lost()[0].is_symlink());
    }

    /// Another program empties a file: its text is in the trash.
    #[test]
    fn text_that_goes_is_kept_in_the_trash() {
        let mut folder = Folder::with(&"text\n".repeat(20));
        fs::write(folder.file(), "").expect("written");
        folder.reconcile(false).expect("works");
        assert!(folder.on_disk().is_some_and(|text| text.is_empty()));
        folder.settle();
        assert_eq!(folder.shared(), Some(&Shared::String(String::new())));
        let trash = fs::read_dir(folder.dir().join(".teamtypev/trash")).expect("there");
        assert_eq!(trash.count(), 1);
    }

    #[test]
    fn a_file_asked_for_twice_is_exchanged_once() {
        let mut folder = Folder::with("one");
        folder.shares("one two");
        let (now, paths) = (folder.now, [folder.path.clone(), folder.path.clone()]);
        let files = folder.files.as_mut().expect("runs");
        files
            .reconcile(&mut folder.doc, now, paths, false)
            .expect("works");
        folder.assert_has("one two", "once");
    }

    #[test]
    fn permissions_stay() {
        let mut folder = Folder::with("#!/bin/sh\n");
        fs::set_permissions(folder.file(), fs::Permissions::from_mode(0o750)).expect("set");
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
        const N: usize = 1500;
        let line = "All work and no play makes Jack a dull boy.\n".to_string();
        for n_bytes in [1_000, 50_000, 1_000_000] {
            let mut content = line.repeat(n_bytes / line.len());
            let mut folder = Folder::with(&content);
            let mut times_us = [vec![], vec![]];
            for n in 0..N {
                content.push(if n % 50 == 49 { '\n' } else { 'x' });
                folder.shares(&content);
                folder.files().set_applied("editor", n as u64);
                // 20 characters per second.
                folder.now += Duration::from_millis(50);
                let start = Instant::now();
                let files = folder.files.as_mut().expect("runs");
                files.save(&mut folder.doc).expect("works");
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
            println!("{n_bytes} bytes: {} files kept", folder.staged().len());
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
        let (now, files) = (folder.now, folder.files.as_mut().expect("runs"));
        files.save(&mut folder.doc).expect("works");
        let start = Instant::now();
        // The second time the missing files count.
        for now in [now, now + QUIET] {
            files
                .reconcile(&mut folder.doc, now, paths.clone(), false)
                .expect("works");
        }
        assert!(folder.dir().join("d/999").exists());
        println!(
            "1000 new files of {} bytes: {:?}",
            line.len() * 100,
            start.elapsed()
        );
    }
}
