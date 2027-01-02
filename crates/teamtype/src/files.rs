// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! The shared document and the shared files on the disk: asks `file_core` what to do, and does it.
//! Design, and which mistakes of a caller the types rule out: `docs/file-store.md`.
//!
//! 1 procedure for every cause: a watcher event, a peer's or an editor's change, a rescan, the end
//! of a Git command, a retry, a timer and a restart all are [`Files::reconcile`].
//!
//! 2 rules that this file must keep:
//! - what others can see (a file, an answer to an editor, a message to a peer) happens only after
//!   [`Files::save`] succeeded; outside this file that is [`Saved`]
//! - whatever is left to do is in `pending`, `save_retry` or `next_sweep`, each with a time later
//!   than now, so [`Files::wake_at`] knows it

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, TryRecvError};
use std::time::{Duration, Instant, SystemTime};

use anyhow::{Context, Result, bail, ensure};
use automerge::sync::{Message, State as SyncState};
use automerge::{ChangeHash, Patch};
use operational_transform::OperationSeq;
use rand::RngExt;
use tracing::{debug, error, warn};

use crate::document::{self, Document};
use crate::editor_protocol::Version;
use crate::file_core::{
    Act, Content, Event, Look, Merge, Staged, State, Watched, same, step, watch,
};
use crate::git_forward;
use crate::path::RelativePath;
use crate::sandbox::{self, Move, Stamp};
use crate::store::{
    self, Applied, Changed, Changes, Damaged, Displaced, Entry, NAME_IF_DISPLACED, NAME_SYNCED,
    Origin, Store, UNSYNCED,
};
use crate::trash;
use crate::types::EditorTextDelta;
use crate::types::{PatchEffect, TextDelta, TextOp, checked_diff};
use crate::written::Written;

/// A content that stays the same for so long is one that somebody meant, not the middle of a save.
/// Programs take less than 1 ms from one write to the next.
pub const QUIET: Duration = Duration::from_millis(200);
/// The same for a file that is gone or empty, or is no text: it may end inside a character, because a
/// program still writes. Neovim with a backup renames the file away, waits
/// twice for the disk, and only then makes it anew: more than 150 ms were seen on a busy disk.
pub const QUIET_WITHOUT_TEXT: Duration = Duration::from_secs(2);
/// A file that changes all the time counts after it had some text for so long. After a longer time
/// without a look, nobody knows whether it changed all the time: it starts anew.
const MAX_BUSY: Duration = Duration::from_secs(2);
/// A file that was taken out of its place is kept for so long, and longer while a program has it open.
const KEEP: Duration = Duration::from_secs(120);
/// The same for one that surely nobody has open to write (`is_staged_closed`): more than a program takes from finding a file
/// by its name to having it open. Linux may write any file to the disk itself within a few seconds; one
/// that is gone by then costs nothing, which counts while someone types.
const KEEP_CLOSED: Duration = Duration::from_millis(50);
/// With more of them than this, the oldest go earlier, until half as many are left: asking which
/// files are open is slow, so it is done for many at once.
const MAX_DISPLACED_BYTES: u64 = 16 * 1024 * 1024;
const MAX_DISPLACED: usize = 1000;
const MIN_KEEP: Duration = Duration::from_secs(5);
/// How often the files that were taken out of their place are looked at.
const SWEEP: Duration = Duration::from_millis(200);
/// That a file is in its place is saved with the next change of the document, or after this time.
const SAVE_FILES: Duration = Duration::from_secs(2);
/// Asking which files are open costs more than looking. For one that is open:
const ASK_AGAIN: Duration = Duration::from_secs(10);
/// Asking never takes more than 1 of so many parts of the time.
const ASK_SHARE: u32 = 50;
/// A file goes to the disk itself once it stayed the same for so long: not for each key.
const SYNC_AFTER: Duration = Duration::from_secs(10);
/// After it failed. Until it works a power cut may cost more of what others wrote, nothing else.
const SYNC_AGAIN: Duration = Duration::from_secs(600);
/// An editor session without an edit for so long is forgotten at a start.
const SESSION_SECS: i64 = 30 * 24 * 60 * 60;
/// The shortest and the longest pause before what failed is tried again.
const MIN_PAUSE: Duration = Duration::from_millis(200);
const MAX_PAUSE: Duration = Duration::from_secs(60);
/// The longest after a save of all: until one works, nobody gets anything.
const MAX_SAVE_PAUSE: Duration = Duration::from_secs(5);

/// When to do something again.
#[derive(Debug, Clone, Copy)]
struct Retry {
    at: Instant,
    failing_since: Option<Instant>,
}

impl Retry {
    const fn at(at: Instant) -> Self {
        Self {
            at,
            failing_since: None,
        }
    }

    /// The longer it has failed, the longer is the pause: each one about twice as long as the last.
    fn failed(&mut self, now: Instant) {
        let since = *self.failing_since.get_or_insert(now);
        self.at = now + now.duration_since(since).clamp(MIN_PAUSE, MAX_PAUSE);
    }
}

/// A shared file that is, or may be, not the same as in the document.
#[derive(Debug)]
struct Pending {
    retry: Retry,
    /// Its content does not count yet.
    sighting: Option<Sighting>,
    /// The last failure that the user was told.
    told: String,
}

/// What `prepare` left to do.
enum Left {
    Nothing,
    /// The exchange, once all is saved.
    Exchange,
    /// It may be quiet then.
    Until(Instant),
}

/// The last look at a file whose content does not count yet.
#[derive(Debug)]
struct Sighting {
    look: Look,
    /// When it last changed: two looks at the same thing with something else in between are not
    /// one state that lasts.
    changed_ns: i128,
    seen: Instant,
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
    matches!(look, Look::File { bytes, .. } if !bytes.is_empty() && std::str::from_utf8(bytes).is_ok())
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
    let is_same = |last: &Sighting| last.look == *look && last.changed_ns == changed_ns;
    if !sighting.as_ref().is_some_and(is_same) {
        let last = sighting.as_ref();
        let went = had_file || last.is_some_and(|last| last.look != Look::Nothing);
        // Nobody knows what happened in a pause between two looks.
        let last = last.filter(|last| now.duration_since(last.seen) <= MAX_BUSY);
        // Written after it was empty for long: only the start of a save.
        let last = last.filter(|last| has_text(&last.look));
        *sighting = Some(Sighting {
            look: copy_of(look),
            changed_ns,
            seen: now,
            same_since: now,
            busy_since: last.map_or(now, |last| last.busy_since),
            wait: if went && !has_text(look) {
                QUIET_WITHOUT_TEXT
            } else {
                QUIET
            },
        });
    }
    // After any pause: nothing changed in it.
    sighting.as_mut().is_some_and(|sighting| {
        sighting.seen = now;
        sighting.counts_at() <= now
    })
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
    /// It may have text that the document lacks and that soon counts.
    is_waiting: bool,
    /// When it had this stamp, it was its base.
    stamp: Option<Stamp>,
    since: Instant,
    /// Not earlier the system is asked again whether surely nobody writes to it.
    lease_after: Instant,
    /// Somebody had it open to write when the system was last asked for a lease.
    is_held: bool,
    /// It was never in the place of a shared file: nobody has a reason to have it open.
    is_unused: bool,
    /// Not earlier it is asked whether the file is open.
    ask_after: Instant,
}

impl Watching {
    const fn new(displaced: Displaced, now: Instant) -> Self {
        Self {
            displaced,
            sighting: None,
            is_waiting: true,
            stamp: None,
            since: now,
            lease_after: now,
            is_held: false,
            is_unused: false,
            ask_after: now,
        }
    }
}

/// Something that others than the editors changed in the document, for the editors.
#[derive(Debug)]
pub enum Change {
    Outside(RelativePath, Outside),
    Peer {
        patches: Vec<Patch>,
        /// Files that were made to keep text of this user's that a peer's file of the same name
        /// displaced.
        copies: Vec<RelativePath>,
    },
}

/// What another program did to a shared file.
#[derive(Debug)]
pub enum Outside {
    Edited(TextDelta),
    /// Text where there was none: no file, or bytes that are no text.
    Made(String),
    MadeBytes,
    Removed,
}

/// Which of these files are open: the answer is on its way, with how long it took.
#[derive(Debug)]
struct Asking {
    names: Vec<u64>,
    answer: Receiver<(Option<Vec<u64>>, Duration)>,
}

/// These files go to the disk itself now; the answer says which are there. Each with what
/// `Files::unsynced` had for it.
#[derive(Debug)]
struct Syncing {
    files: Vec<(RelativePath, Instant)>,
    answer: Receiver<Vec<Option<i64>>>,
}

/// The document and the files of one shared directory. Only `edit`, `put`, `receive` and
/// `reconcile` change the document, and only this struct saves it.
#[derive(Debug)]
pub struct Files {
    base_dir: PathBuf,
    doc: Document,
    store: Store,
    /// As in memory; a file without an entry is `Entry::NEW`.
    entries: HashMap<RelativePath, Entry>,
    displaced: HashMap<u64, Watching>,
    applied: HashMap<String, Applied>,
    /// Git runs: no file is read or written.
    is_paused: bool,
    /// When `reconcile` was last called.
    now: Instant,
    /// The files that need a look, each with the time for it.
    pending: HashMap<RelativePath, Pending>,
    next_sweep: Option<Instant>,
    asking: Option<Asking>,
    /// The files whose last change may not be on the disk itself, and when they go there.
    unsynced: HashMap<RelativePath, Instant>,
    syncing: Option<Syncing>,
    next_sync: Option<Instant>,
    /// When what is known of the files is saved, if nothing else is before.
    save_files_at: Option<Instant>,
    written: Written,
    /// Files of which a power cut may have changed what is there, with what the store tells of the ones
    /// taken out of their place. See `check_after_power_cut`.
    suspects: HashMap<RelativePath, Vec<(u64, Displaced)>>,
    /// Not earlier it is asked which files are open, but for the ones that were never used, which
    /// failures leave: they would pile up.
    ask_after: Instant,
    /// The last save failed. Nothing else is done before that works.
    save_retry: Option<Retry>,
    /// The last failure of a save that the user was told.
    save_told: String,
    // Not saved yet: what the document has after these heads, and:
    saved_heads: Vec<ChangeHash>,
    n_saved_operations: usize,
    changed_entries: HashSet<RelativePath>,
    changed_displaced: HashSet<u64>,
    changed_sessions: HashSet<String>,
    /// Staged files that nothing needs any more once this is saved.
    drops: Vec<u64>,
    /// For the editors.
    changes: Vec<Change>,
    #[cfg(test)]
    pub fail_saves: bool,
    n_trashed: u64,
}

/// Proof that all of the document is saved; it cannot change as long as this exists. What may leave
/// the daemon comes only from here.
#[derive(Debug)]
pub struct Saved<'a>(&'a mut Files);

impl Saved<'_> {
    /// The next message for this peer; it must be sent.
    #[must_use]
    pub fn message(&mut self, peer: &mut SyncState) -> Option<Message> {
        self.0.doc.generate_sync_message(peer)
    }

    /// Whether the peer was sent all of the document.
    pub fn all_sent(&mut self, peer: &SyncState) -> bool {
        self.0.doc.all_sent(peer)
    }

    pub const fn doc(&self) -> &Document {
        &self.0.doc
    }

    #[must_use]
    pub fn heads(&mut self) -> Vec<ChangeHash> {
        self.0.doc.get_heads()
    }
}

impl Files {
    /// Opens the store of `base_dir`. `actor` (hexadecimal) stays the same across restarts; changes
    /// carry the `label`. All files of the document need a `reconcile` then, and those on the disk
    /// too, which the caller must list.
    ///
    /// # Errors
    ///
    /// See [`Store::open`]; [`Damaged`] also when the saved document is. Nothing is changed then.
    pub fn open(base_dir: &Path, now: Instant, actor: &str, label: Option<&str>) -> Result<Self> {
        if sandbox::pin_base_dir(base_dir).is_none() {
            bail!(
                "'{}' cannot be told from another directory",
                base_dir.display()
            );
        }
        let (store, mut saved) = Store::open(base_dir)?;
        let (mut doc, saved_heads) = if saved.changes.is_empty() {
            (Document::default(), vec![])
        } else {
            let mut doc = Document::try_load(&saved.changes).context(Damaged)?;
            let heads = doc.get_heads();
            (doc, heads)
        };
        saved.find_contents(&doc).context(Damaged)?;
        let n_saved_operations = doc.n_operations();
        doc.set_actor_from_hex(actor);
        if let Some(label) = label {
            doc.set_label(label);
        }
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
        let oldest = unix_secs() - SESSION_SECS;
        let forgotten = saved.applied.extract_if(|_, applied| applied.at < oldest);
        let changed_sessions = forgotten.map(|(session, _)| session).collect();
        let mut suspects: HashMap<_, Vec<_>> = HashMap::new();
        if saved.is_other_boot {
            let unsynced = saved.files.iter().filter(|(_, entry)| is_unsure(entry));
            suspects.extend(unsynced.map(|(path, _)| (path.clone(), vec![])));
            for (name, displaced) in saved.displaced.drain() {
                let of_file = suspects.entry(displaced.path.clone()).or_default();
                of_file.push((name, displaced));
            }
        }
        let displaced = saved.displaced.into_iter();
        let mut files = Self {
            base_dir: base_dir.to_path_buf(),
            doc,
            store,
            entries: saved.files,
            displaced: displaced
                .map(|(name, displaced)| (name, Watching::new(displaced, now)))
                .collect(),
            applied: saved.applied,
            is_paused: false,
            now,
            pending: HashMap::new(),
            next_sweep: Some(now),
            unsynced: HashMap::new(),
            syncing: None,
            next_sync: None,
            save_files_at: None,
            written: Written::default(),
            suspects,
            asking: None,
            ask_after: now,
            save_retry: None,
            save_told: String::new(),
            saved_heads,
            n_saved_operations,
            changed_entries: HashSet::new(),
            changed_displaced: HashSet::new(),
            changed_sessions,
            // Staged by a process that died before it saved what for.
            drops: unknown,
            changes: vec![],
            #[cfg(test)]
            fail_saves: false,
            n_trashed: 0,
        };
        files.drop_unneeded();
        files.look_at_all();
        let suspects: Vec<_> = files.suspects.keys().cloned().collect();
        let entries = files.entries.iter();
        let unsynced = entries.filter(|(_, entry)| entry.synced_ns <= UNSYNCED);
        let unsynced: Vec<_> = unsynced.map(|(path, _)| path.clone()).collect();
        for path in suspects {
            files.mark(path);
        }
        for path in unsynced {
            files.mark_unsynced(path);
        }
        Ok(files)
    }

    /// The document as it is in memory. What leaves the daemon comes from [`Files::saved`].
    pub const fn doc(&self) -> &Document {
        &self.doc
    }

    /// As [`Document::since_version`].
    pub fn since_version(
        &mut self,
        path: &RelativePath,
        content: &str,
        version: &Version,
    ) -> Option<Vec<TextDelta>> {
        self.doc.since_version(path, content, version)
    }

    /// The text of a file up to which the document has everything: the last one written or merged.
    #[cfg(test)]
    pub fn base(&self, path: &RelativePath) -> Option<&Vec<u8>> {
        self.entries.get(path).and_then(base_of)
    }

    #[cfg(test)]
    pub const fn doc_mut(&mut self) -> &mut Document {
        &mut self.doc
    }

    /// Applies an edit to the text of a file. `from`: the editor session and the number of the edit
    /// in it, from 1 without gaps; `false`: it was applied already, maybe before a restart.
    ///
    /// # Errors
    ///
    /// When there is no such text, the edit does not fit it, or one before it is missing. Nothing
    /// changed then, so the next edit has this number.
    pub fn edit(
        &mut self,
        path: &RelativePath,
        delta: &TextDelta,
        from: Option<(&str, u64)>,
    ) -> Result<bool> {
        if let Some((session, n)) = from {
            let last = self.applied(session).unwrap_or(0);
            if n <= last {
                return Ok(false);
            }
            ensure!(n - last == 1, "edit {n} came after edit {last}");
        }
        let Some(document::Content::String(text)) = self.doc.current_file_content(path) else {
            bail!("{path} is no shared text");
        };
        let deleted = delta.0.iter().map(|op| match op {
            TextOp::Delete(n) => *n,
            _ => 0,
        });
        let deleted: usize = deleted.sum();
        let is_loss = deleted >= trash::MIN_DELETED_CHARS
            && trash::is_mass_deletion(text.chars().count(), deleted);
        let text = is_loss.then(|| text.clone());
        self.doc.apply_delta_to_doc(delta, path)?;
        if let Some(text) = text {
            self.keep_in_trash(path, &text);
        }
        self.mark(path.clone());
        if let Some((session, n)) = from {
            self.set_applied(session, n);
        }
        Ok(true)
    }

    fn set_applied(&mut self, session: &str, n: u64) {
        let version = Some(Version {
            heads: vec![],
            ahead: vec![],
        });
        let at = unix_secs();
        let applied = Applied { n, at, version };
        self.applied.insert(session.to_string(), applied);
        self.changed_sessions.insert(session.to_string());
    }

    /// Knows the session from now on, before its first edit.
    pub fn begin_session(&mut self, session: &str) {
        self.set_applied(session, 0);
    }

    /// As [`Applied::sent`]; `is_current`: the editor's text is then the document's.
    pub fn sent(
        &mut self,
        session: &str,
        is_current: bool,
        deltas: impl Iterator<Item = EditorTextDelta>,
    ) {
        let heads = is_current.then(|| {
            let heads = self.doc.get_heads();
            heads.iter().map(ToString::to_string).collect()
        });
        if let Some(applied) = self.applied.get_mut(session) {
            applied.sent(heads, deltas);
            self.changed_sessions.insert(session.to_string());
        }
    }

    /// The answer to `applied`.
    pub fn answer(&self, session: &str) -> serde_json::Value {
        Applied::answer(self.applied.get(session))
    }

    /// Bars a session of which nothing came from ever being opened. To save before anyone is told
    /// that nothing came.
    pub fn bar_session(&mut self, session: &str) {
        if !self.applied.contains_key(session) {
            let (n, at, version) = (Applied::BARRED, unix_secs(), None);
            let barred = Applied { n, at, version };
            self.applied.insert(session.to_string(), barred);
            self.changed_sessions.insert(session.to_string());
        }
    }

    /// Whether the name of the session is taken.
    #[must_use]
    pub fn knows_session(&self, session: &str) -> bool {
        self.applied.contains_key(session)
    }

    /// A barred session stays until it is old: its `open` may still come.
    pub fn forget_session(&mut self, session: &str) {
        if self.applied(session).is_some() && self.applied.remove(session).is_some() {
            self.changed_sessions.insert(session.to_string());
        }
    }

    /// The document has all edits of this session up to this number; `None`: it is not known, or
    /// was forgotten. An editor may be told once it is [`Saved`].
    #[must_use]
    pub fn applied(&self, session: &str) -> Option<u64> {
        self.applied.get(session).and_then(Applied::last)
    }

    /// An editor opened a file that the document does not have: it gets the editor's text. That and
    /// the text of the file come from one another (the editor read the file; another program may have
    /// written it since; the editor may have unsaved text), so what both have is the base. From an
    /// empty one, it would be there twice.
    pub fn open_text(&mut self, path: &RelativePath, text: &str) {
        let (look, at) =
            sandbox::look(&self.base_dir, &self.base_dir.join(path), &mut self.written);
        if let Look::File { bytes, .. } = &look
            && let Ok(on_disk) = std::str::from_utf8(bytes)
            && !self.entries.contains_key(path)
        {
            let both = checked_diff(text, on_disk).into_iter();
            let both = both.filter_map(|chunk| match chunk {
                dissimilar::Chunk::Equal(text) => Some(text),
                _ => None,
            });
            let base = Some(both.collect::<String>().into_bytes());
            let entry = Entry {
                state: State::Clean { base },
                elsewhere: at.is_elsewhere,
                ..Entry::NEW
            };
            self.entries.insert(path.clone(), entry);
            self.changed_entries.insert(path.clone());
            self.mark_unsynced(path.clone());
        }
        self.put(path, Some(document::Content::String(text.to_string())));
    }

    /// What other programs and peers changed since the last call, in the order in which the
    /// document got it. Editors must take it into account before anything that comes to the document
    /// later; it may leave the daemon once it is [`Saved`].
    #[must_use]
    pub fn changes(&mut self) -> Vec<Change> {
        std::mem::take(&mut self.changes)
    }

    /// Git runs: until `resume`, `reconcile` only saves.
    pub const fn pause(&mut self) {
        self.is_paused = true;
    }

    /// Any file may have changed: like `look_at_all`.
    pub fn resume(&mut self) {
        self.is_paused = false;
        self.look_at_all();
    }

    /// What peers can get.
    #[must_use]
    pub fn saved_heads(&self) -> &[ChangeHash] {
        &self.saved_heads
    }

    #[must_use]
    pub const fn is_paused(&self) -> bool {
        self.is_paused
    }

    /// Why the file is not yet the same as in the document, or not yet merged: `Err` has the last
    /// failure, which is tried again. `Ok(false)`: soon it is.
    ///
    /// # Errors
    ///
    /// See above.
    pub fn is_settled(&self, path: &RelativePath) -> Result<bool> {
        ensure!(!self.is_save_failing(), "{}", self.save_told);
        match self.pending.get(path) {
            None => Ok(true),
            Some(pending) if pending.retry.failing_since.is_some() => {
                bail!("{}", pending.told)
            }
            Some(_) => Ok(false),
        }
    }

    /// Whether the last save failed: nothing leaves the daemon until it works.
    #[must_use]
    pub const fn is_save_failing(&self) -> bool {
        self.save_retry.is_some()
    }

    /// The files that could not be read or written, each with why.
    pub fn failures(&self) -> impl Iterator<Item = (&RelativePath, &str)> {
        let failing = (self.pending.iter()).filter(|(_, pending)| {
            pending.retry.failing_since.is_some() && !pending.told.is_empty()
        });
        failing.map(|(path, pending)| (path, pending.told.as_str()))
    }

    /// Whether anything waits until it is quiet, and nothing failed with it: the document may get
    /// text that is on the disk already.
    #[must_use]
    pub fn is_waiting(&self) -> bool {
        let mut pending = self.pending.values();
        let mut displaced = self.displaced.values();
        pending.any(|pending| pending.retry.failing_since.is_none())
            || displaced.any(|watching| watching.is_waiting)
    }

    /// How many files need a look, now or later.
    #[must_use]
    pub fn n_waiting(&self) -> usize {
        self.pending.len()
    }

    /// Whether there may be something to do for this file.
    #[must_use]
    pub fn needs_look(&self, path: &RelativePath) -> bool {
        self.pending.contains_key(path)
    }

    /// Makes `content` the shared content of the file; `None` removes it.
    pub fn put(&mut self, path: &RelativePath, content: Option<document::Content>) {
        put(&mut self.doc, path, content);
        self.mark(path.clone());
    }

    /// Takes a peer's message. What it changed is in [`Saved::changes`].
    ///
    /// # Errors
    ///
    /// When the document refuses the message; nothing changed then.
    pub fn receive(&mut self, message: Message, peer: &mut SyncState) -> Result<()> {
        let patches = self
            .doc
            .try_receive_sync_message_log_patches(message, peer)?;
        let copies = self.doc.take_conflict_copies();
        for (path, text) in self.doc.take_lost_texts() {
            self.n_trashed += 1;
            match trash::keep_whole(&self.base_dir, &path, &text, self.n_trashed) {
                Ok(file) => {
                    warn!(
                        "Someone deleted {path} while it was changed here, so it is gone for everyone. Its whole text is kept in {}",
                        file.display()
                    );
                    trash::prune(&self.base_dir);
                }
                Err(error) => warn!(
                    "Someone deleted {path} while it was changed here, so it is gone for everyone. Its text could not be kept in the trash: {error:#}. `teamtypev history` has it"
                ),
            }
        }
        for effect in PatchEffect::from_crdt_patches(&patches) {
            match effect {
                PatchEffect::FileChange(delta) => self.mark(delta.file_path),
                PatchEffect::FileRemoval(path) | PatchEffect::FileBytes(path, _) => self.mark(path),
                PatchEffect::NoEffect => {}
            }
        }
        for copy in &copies {
            self.mark(copy.clone());
        }
        self.changes.push(Change::Peer { patches, copies });
        Ok(())
    }

    /// Every file may have changed: after lost events, or a finished first join. The
    /// caller also lists the files on the disk, for new ones.
    pub fn look_at_all(&mut self) {
        let known = self.entries.keys().cloned();
        let mut paths = self.doc.files();
        paths.extend(known);
        for path in paths {
            self.mark(path);
        }
    }

    /// The file needs a look at the next call.
    fn mark(&mut self, path: RelativePath) {
        if git_forward::excluded(&path) {
            return;
        }
        let now = self.now;
        let pending = (self.pending.entry(path)).or_insert_with(|| Pending {
            retry: Retry::at(now),
            sighting: None,
            told: String::new(),
        });
        pending.retry.at = now;
    }

    /// When to call `reconcile` if nothing else happens until then: something waits, failed, or is
    /// watched. Right after a `reconcile` this is later than its `now`.
    #[must_use]
    pub fn wake_at(&self) -> Option<Instant> {
        if let Some(retry) = self.save_retry {
            return Some(retry.at);
        }
        if self.is_paused {
            return None;
        }
        let pending = self.pending.values().map(|pending| pending.retry.at);
        pending
            .chain(self.next_sweep)
            .chain(self.next_sync)
            .chain(self.save_files_at)
            .min()
    }

    /// Saves the document and the applied edits, with all else, in one transaction, and waits for the
    /// disk; does nothing if they are saved. What may leave the daemon comes from what this gives.
    ///
    /// # Errors
    ///
    /// When it cannot be saved; `wake_at` then asks for `reconcile`, which tries again.
    pub fn saved(&mut self) -> Result<Saved<'_>> {
        // Only what leaves counts. That a file is in its place now is saved with the next change: the
        // store has that it was to go there.
        if self.save_retry.is_some()
            || self.doc.get_heads() != self.saved_heads
            || !self.changed_sessions.is_empty()
        {
            self.save()?;
        }
        Ok(Saved(self))
    }

    fn save(&mut self) -> Result<()> {
        let result = self.save_all();
        if let Err(error) = &result {
            self.save_failed(error);
        } else {
            self.save_files_at = None;
            self.save_retry = None;
            self.save_told.clear();
            self.drop_unneeded();
        }
        result
    }

    fn save_failed(&mut self, error: &anyhow::Error) {
        let text = format!("{error:#}");
        if self.save_told != text {
            error!("Could not save the shared document: {text}. TeamTypeV tries again.");
            self.save_told = text;
        }
        let now = self.now;
        let retry = self.save_retry.get_or_insert_with(|| Retry::at(now));
        retry.failed(now);
        retry.at = retry.at.min(now + MAX_SAVE_PAUSE);
    }

    fn save_all(&mut self) -> Result<()> {
        #[cfg(test)]
        ensure!(!self.fail_saves, "told to fail");
        let heads = self.doc.get_heads();
        if self.save_retry.is_none()
            && heads == self.saved_heads
            && self.changed_entries.is_empty()
            && self.changed_displaced.is_empty()
            && self.changed_sessions.is_empty()
        {
            return Ok(());
        }
        // Each operation takes about 1 byte. Making the bytes of millions takes seconds; saving the
        // whole document does not.
        let n_operations = self.doc.n_operations();
        let n_added = n_operations.saturating_sub(self.n_saved_operations);
        let mut wants_all = self.store.wants_all(n_added);
        let mut bytes = if heads == self.saved_heads || wants_all {
            vec![]
        } else {
            self.doc.save_after(&self.saved_heads)
        };
        wants_all |= self.store.wants_all(bytes.len());
        if wants_all {
            bytes = self.doc.save();
        }
        let changed = Changed {
            changes: if wants_all {
                Changes::All(&bytes)
            } else {
                Changes::Added(&bytes)
            },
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
                .map(|session| (session.as_str(), self.applied.get(session).cloned()))
                .collect(),
            ends_other_boot: self.suspects.is_empty(),
        };
        self.store.save(&changed)?;
        self.saved_heads = heads;
        self.n_saved_operations = n_operations;
        self.changed_entries.clear();
        self.changed_displaced.clear();
        self.changed_sessions.clear();
        Ok(())
    }

    /// The file changed, by the daemon or by another program: it goes to the disk itself later.
    fn mark_unsynced(&mut self, path: RelativePath) {
        let at = self.now + SYNC_AFTER;
        self.unsynced.insert(path, at);
        self.next_sync = Some(self.next_sync.map_or(at, |next| next.min(at)));
    }

    /// Another program changed a file: until that is saved, what a power cut leaves of it is taken for its
    /// change. Of an exchange the store has that it was to happen, so that can wait.
    fn save_soon(&mut self) {
        let at = self.now + SWEEP;
        self.save_files_at = Some(self.save_files_at.map_or(at, |due| due.min(at)));
    }

    /// Another program may write a file anew as it was: a power cut can take that back too.
    fn check_synced(&mut self, path: &RelativePath, look: &Look, at: sandbox::Place) {
        if let Some(entry) = self.entries.get_mut(path)
            && matches!(look, Look::File { .. })
            && entry.synced_ns > UNSYNCED
            && entry.synced_ns != synced_ns(at.changed_ns)
        {
            entry.synced_ns = if is_displaced(&self.displaced, path) {
                UNSYNCED
            } else {
                NAME_IF_DISPLACED
            };
            self.changed_entries.insert(path.clone());
            self.save_soon();
            self.mark_unsynced(path.clone());
        }
    }

    /// Sends the files that rest to the disk itself, on another thread, and notes which are there.
    fn sync_rested(&mut self) {
        let now = self.now;
        if self.next_sync.is_none_or(|at| at > now) {
            return;
        }
        if let Some(Syncing { answer, .. }) = &self.syncing {
            let are_synced = match answer.try_recv() {
                Err(TryRecvError::Empty) => {
                    self.next_sync = Some(now + SWEEP);
                    return;
                }
                Err(TryRecvError::Disconnected) => vec![],
                Ok(answer) => answer,
            };
            let files = self.syncing.take().map(|it| it.files).unwrap_or_default();
            let are_synced = are_synced.into_iter().chain(std::iter::repeat(None));
            for ((path, at), synced_ns) in files.into_iter().zip(are_synced) {
                self.note_synced(&path, at, synced_ns);
            }
        }
        let due = self.unsynced.iter().filter(|(_, at)| **at <= now);
        let files: Vec<_> = due.map(|(path, at)| (path.clone(), *at)).collect();
        if files.is_empty() {
            self.next_sync = self.unsynced.values().min().copied();
            return;
        }
        let (tx, rx) = std::sync::mpsc::channel();
        let base_dir = self.base_dir.clone();
        let paths: Vec<_> = files.iter().map(|(path, _)| path.clone()).collect();
        let sync = move || {
            let _ = tx.send(sync_files(&base_dir, &paths));
        };
        // The tests need the answer at the same step each time.
        #[cfg(test)]
        sync();
        #[cfg(not(test))]
        std::thread::spawn(sync);
        self.syncing = Some(Syncing { files, answer: rx });
        self.next_sync = Some(now + SWEEP);
    }

    fn note_synced(&mut self, path: &RelativePath, at: Instant, synced_ns: Option<i64>) {
        if self.unsynced.get(path) != Some(&at) {
            // It changed again.
            return;
        }
        let Some(synced_ns) = synced_ns else {
            self.unsynced.insert(path.clone(), self.now + SYNC_AGAIN);
            return;
        };
        self.unsynced.remove(path);
        if !self.suspects.contains_key(path)
            && let Some(entry) = self.entries.get_mut(path)
        {
            entry.synced_ns = synced_ns;
            self.changed_entries.insert(path.clone());
            // Another program may have written it again since.
            self.mark(path.clone());
        }
    }

    /// The daemon ends in order: the computer may be turned off next.
    ///
    /// # Errors
    ///
    /// When it cannot be saved that the files are on the disk itself.
    pub fn sync_all(&mut self) -> Result<()> {
        let files: Vec<_> = self.unsynced.clone().into_iter().collect();
        let paths: Vec<_> = files.iter().map(|(path, _)| path.clone()).collect();
        let are_synced = sync_files(&self.base_dir, &paths);
        for ((path, at), synced_ns) in files.into_iter().zip(are_synced) {
            self.note_synced(&path, at, synced_ns);
        }
        self.save()
    }

    /// The computer was started again, maybe after a power cut, and the last change of this file was
    /// not surely on the disk itself: what is there may be an older content, a part of one, or nothing,
    /// and a file taken out of its place may be back in it. None of that is a change that somebody
    /// made. The document has all text up to the saved contents, so it is what the file gets.
    ///
    /// What the user wrote since the start is merged as always. When nobody can tell the two apart,
    /// both are kept: one in `.teamtypev/lost-*`, and the user is told.
    fn check_after_power_cut(&mut self, path: &RelativePath) -> Result<()> {
        if !self.suspects.contains_key(path) {
            return Ok(());
        }
        let (look, at) = self.look(path)?;
        let displaced = &self.suspects[path];
        let entry = self.entries.get(path);
        // The staged files, each with what it has if the exchange happened.
        let mut staged: Vec<(u64, &Content)> = vec![];
        // The newest first.
        let mut known: Vec<(Content, Option<Origin>)> = vec![];
        if let Some(entry) = entry {
            if let State::Intent {
                base,
                new,
                staged: file,
            } = &entry.state
            {
                known.push((new.clone(), entry.new_from.clone()));
                staged.push((file.name, base));
            }
            let (State::Clean { base } | State::Intent { base, .. }) = &entry.state;
            known.push((base.clone(), entry.base_from.clone()));
        }
        for (name, displaced) in displaced {
            if displaced.base.is_some() {
                known.push((displaced.base.clone(), displaced.from.clone()));
            }
            staged.push((*name, &displaced.base));
        }
        let of_document = Some(Origin::text_at(self.doc.get_heads()));
        known.push((shared(&self.doc, path), of_document));

        let names: Vec<u64> = staged.iter().map(|(name, _)| *name).collect();
        let mut lost = vec![];
        // What is staged is not in the place: an exchange happens to both or to none.
        let mut elsewhere: Vec<Content> = vec![];
        let mut are_all_there = !staged.is_empty();
        for &(name, base) in &staged {
            match sandbox::look_staged(&self.base_dir, name) {
                Look::Unknown => bail!("cannot tell what is staged for it"),
                Look::Nothing => {
                    are_all_there = false;
                    if base.is_none() {
                        // It came to its place.
                        elsewhere.push(None);
                    }
                }
                Look::File { bytes, .. } => {
                    if is_torn(&bytes, known.iter()) {
                        self.drops.push(name);
                    } else {
                        lost.push(name);
                    }
                    elsewhere.push(Some(bytes));
                }
                Look::Strange { .. } => lost.push(name),
            }
        }
        let found = match look {
            Look::File { bytes, .. } => Some(bytes),
            _ => None,
        };
        // All that were in the place or should come there; the same content can be there more than once.
        let mut possible: Vec<_> = known.iter().take(known.len() - 1).collect();
        for gone in &elsewhere {
            if let Some(i) = (possible.iter()).rposition(|(known, _)| same(known, gone)) {
                possible.remove(i);
            }
        }
        let is_name_known = entry.is_some_and(|entry| {
            entry.synced_ns > UNSYNCED
                || entry.synced_ns == NAME_SYNCED
                || entry.synced_ns == NAME_IF_DISPLACED && are_all_there
        });
        let judged = judge(found.as_ref(), at, &known, &possible, is_name_known);
        // Without an entry it may be a new file.
        let is_ours = entry.map_or_else(|| judged.is_known && found.is_some(), is_unsure);
        let mut kept = vec![];
        for name in lost {
            kept.push(sandbox::keep_staged(&self.base_dir, name)?);
        }
        if is_ours {
            for bytes in &judged.keep {
                let name = rand::rng().random();
                sandbox::stage(&self.base_dir, name, bytes, &self.base_dir.join(path))?;
                kept.push(sandbox::keep_staged(&self.base_dir, name)?);
            }
            if let Some(what) = judged.what {
                warn!(
                    "The computer was started again before {path} was surely on the disk. {what}. What else there was is in .teamtypev: {}",
                    names_of(&kept)
                );
                kept.clear();
            }
            let (base, base_from) = judged.base;
            let entry = Entry {
                base_from,
                state: State::Clean { base },
                elsewhere: at.is_elsewhere,
                ..Entry::NEW
            };
            if base_of(&entry).is_some() {
                self.entries.insert(path.clone(), entry);
            } else {
                self.entries.remove(path);
            }
            self.changed_entries.insert(path.clone());
        }
        if !kept.is_empty() {
            warn!(
                "The computer was started again before {path} was surely on the disk. An older file of this name had a text that TeamTypeV does not know; it is kept in .teamtypev: {}",
                names_of(&kept)
            );
        }
        self.changed_displaced.extend(names);
        self.suspects.remove(path);
        self.mark_unsynced(path.clone());
        Ok(())
    }

    fn drop_unneeded(&mut self) {
        for name in std::mem::take(&mut self.drops) {
            match sandbox::drop_staged(&self.base_dir, name) {
                Ok(None) => {}
                Ok(Some(lost)) => warn!(
                    "Something that is no readable file was in the place of a shared file; it is kept at {}",
                    lost.display()
                ),
                Err(error) => {
                    debug!("Could not remove a staged file: {error:#}");
                    self.drops.push(name);
                    self.next_sweep.get_or_insert(self.now + MAX_PAUSE);
                }
            }
        }
    }

    /// Brings the document and the files together: merges what other programs changed, then puts
    /// the document's text on the disk. `seen`: what a watcher or a listing of the disk named, also
    /// directories; what else needs a look is known here. Not to call once the shared directory is
    /// gone. `joining`: see `Event::Place`.
    ///
    /// Reads every one of these files, and compares it with its base. One save for all files
    /// together, and no wait for the disk but for that save.
    ///
    /// # Errors
    ///
    /// The last thing that failed. The user was told each new failure (`warn!`), the other files are
    /// done, and `wake_at` asks for the next try: a caller needs to do nothing.
    pub fn reconcile(
        &mut self,
        now: Instant,
        seen: impl IntoIterator<Item = RelativePath>,
        joining: bool,
    ) -> Result<()> {
        self.now = now;
        self.mark_seen(seen);
        if self.is_paused {
            return self.save();
        }
        if self.save_retry.is_some() {
            // Before anything more is staged.
            self.save()?;
        }
        let mut result = Ok(());
        for path in self.due() {
            let checked = self.check_after_power_cut(&path);
            if checked.is_err() {
                self.note(&path, checked.map(|()| Left::Nothing), &mut result);
                continue;
            }
            if matches!(self.entries.get(&path), Some(entry) if matches!(entry.state, State::Intent { .. }))
            {
                let left = self.settle(&path);
                if !matches!(left, Ok(Left::Nothing)) {
                    self.note(&path, left, &mut result);
                }
            }
        }
        if self.next_sweep.is_some_and(|at| at <= now) {
            self.sweep();
        }
        self.sync_rested();
        let mut staged = vec![];
        loop {
            let due = self.due();
            if due.is_empty() {
                break;
            }
            for path in due {
                let left = self.prepare(&path, joining);
                if matches!(left, Ok(Left::Exchange)) {
                    staged.push(path.clone());
                }
                self.note(&path, left, &mut result);
            }
        }
        let is_due = self.save_files_at.is_some_and(|at| at <= now);
        if is_due || !staged.is_empty() {
            self.save()?;
        } else {
            self.saved()?;
        }
        for path in staged {
            let left = self.exchange(&path);
            self.note(&path, left, &mut result);
        }
        if !self.changed_entries.is_empty()
            || !self.changed_displaced.is_empty()
            || !self.drops.is_empty()
        {
            self.save_files_at.get_or_insert(now + SAVE_FILES);
        }
        result
    }

    /// A directory that went or came stands for all files below it.
    fn mark_seen(&mut self, seen: impl IntoIterator<Item = RelativePath>) {
        let mut unknown = HashSet::new();
        for path in seen {
            if !self.entries.contains_key(&path) && !self.doc.file_exists(&path) {
                unknown.insert(path.clone());
            }
            self.mark(path);
        }
        if unknown.is_empty() {
            return;
        }
        let known = self.entries.keys().cloned().chain(self.doc.files());
        let is_below = |path: &RelativePath| {
            let above = path.ancestors().skip(1);
            above
                .filter_map(|it| it.to_str())
                .filter(|it| !it.is_empty())
                .any(|it| unknown.contains(&RelativePath::new(it)))
        };
        let mut below = vec![];
        below.extend(known.filter(is_below));
        for path in below {
            self.mark(path);
        }
    }

    fn due(&self) -> Vec<RelativePath> {
        let due = self.pending.iter();
        let mut due: Vec<_> = due
            .filter(|(_, pending)| pending.retry.at <= self.now)
            .map(|(path, _)| path.clone())
            .collect();
        due.sort_unstable_by(|a, b| a.as_os_str().cmp(b.as_os_str()));
        due
    }

    /// Remembers what is left to do for this file, and when.
    fn note(&mut self, path: &RelativePath, left: Result<Left>, result: &mut Result<()>) {
        if matches!(left, Ok(Left::Nothing)) {
            self.pending.remove(path);
            return;
        }
        let Some(pending) = self.pending.get_mut(path) else {
            return;
        };
        match left {
            Ok(Left::Until(at)) => pending.retry = Retry::at(at),
            // If it fails, or is not reached.
            Ok(Left::Nothing | Left::Exchange) => pending.retry.failed(self.now),
            Err(error) => {
                pending.retry.failed(self.now);
                pending.sighting = None;
                let error = error.context(format!("Shared file {path}"));
                let text = format!("{error:#}");
                if pending.told != text {
                    warn!("{text}. TeamTypeV tries again.");
                    pending.told = text;
                }
                *result = Err(error);
            }
        }
    }

    /// Looks at the files that were taken out of their place: another program may still write them.
    fn sweep(&mut self) {
        let now = self.now;
        let leaving = self.may_go();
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
            watching.is_waiting = !is_base && !quiet && matches!(look, Look::File { .. });
            // A write in the same tick of the clock would leave the same stamp.
            watching.stamp = stamp.filter(|stamp| is_base && is_past(stamp));
            match watch(base, look, quiet, may_go) {
                Watched::Keep => {}
                Watched::Changed(merge) => {
                    let base = merge.outside.clone();
                    watching.displaced.base = base;
                    watching.sighting = None;
                    watching.since = now;
                    let path = watching.displaced.path.clone();
                    self.changed_displaced.insert(name);
                    let from = watching.displaced.from.take();
                    watching.displaced.from = self.take_in(&path, merge, from);
                    self.mark(path);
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
    fn may_go(&mut self) -> HashSet<u64> {
        let now = self.now;
        let mut leaving = HashSet::new();
        for (&name, watching) in &mut self.displaced {
            let age = now.duration_since(watching.since);
            if age < KEEP_CLOSED || now < watching.lease_after {
                continue;
            }
            let is_closed = sandbox::is_staged_closed(&self.base_dir, name);
            watching.is_held = is_closed == Some(false);
            if is_closed == Some(true) {
                leaving.insert(name);
            } else {
                // Many can be open for long.
                watching.lease_after = now + (age / 8).min(ASK_AGAIN);
            }
        }
        let size = |watching: &Watching| {
            let bytes = watching.displaced.base.as_ref();
            bytes.map_or(0, |bytes| bytes.len() as u64)
        };
        let n_bytes: u64 = self.displaced.values().map(size).sum();
        let is_full = self.displaced.len() > MAX_DISPLACED || n_bytes > MAX_DISPLACED_BYTES;
        let mut newest_first: Vec<_> = self.displaced.iter().collect();
        newest_first.sort_unstable_by_key(|(_, watching)| std::cmp::Reverse(watching.since));
        let (mut due, mut n_newer_bytes, mut has_unused) = (vec![], 0, false);
        for (n, (name, watching)) in newest_first.into_iter().enumerate() {
            n_newer_bytes += size(watching);
            let is_too_many = n >= MAX_DISPLACED / 2 || n_newer_bytes > MAX_DISPLACED_BYTES / 2;
            let keep = if watching.is_unused {
                Duration::ZERO
            } else if is_full && is_too_many {
                MIN_KEEP
            } else {
                KEEP
            };
            let age = now.duration_since(watching.since);
            // `/proc` does not tell of mapped files and other users.
            let may_ask = !watching.is_held && watching.ask_after <= now;
            if age >= keep && may_ask && !leaving.contains(name) {
                has_unused |= watching.is_unused;
                due.push((*name, is_full && is_too_many && age >= KEEP));
            }
        }
        let due: HashMap<u64, bool> = due.into_iter().collect();
        let may_ask = now >= self.ask_after || has_unused;
        if self.asking.is_none() && may_ask && !due.is_empty() {
            self.ask_what_is_open(due.keys().copied().collect());
        }
        let Some(Asking { names, answer }) = &self.asking else {
            return leaving;
        };
        let (open, took) = match answer.try_recv() {
            Err(TryRecvError::Empty) => return leaving,
            Ok(answer) => answer,
            Err(TryRecvError::Disconnected) => (None, Duration::ZERO),
        };
        // A later answer is as good: nobody opens them under their new names, so who has one open now
        // had it open then.
        let may_go = |name: &u64| {
            let is_too_many = *due.get(name)?;
            (open.as_ref())
                .map_or(is_too_many, |open| !open.contains(name))
                .then_some(*name)
        };
        leaving.extend(names.iter().filter_map(may_go));
        self.ask_after = now + ASK_SHARE * took;
        for name in names {
            if let Some(watching) = self.displaced.get_mut(name) {
                watching.ask_after = now + ASK_AGAIN;
            }
        }
        self.asking = None;
        leaving
    }

    /// Asks on another thread: it can take seconds.
    fn ask_what_is_open(&mut self, names: Vec<u64>) {
        let (tx, rx) = std::sync::mpsc::channel();
        let (base_dir, asked) = (self.base_dir.clone(), names.clone());
        let ask = move || {
            let started = Instant::now();
            let open = sandbox::staged_open_to_write(&base_dir, &names);
            let _ = tx.send((open, started.elapsed()));
        };
        // The tests need the answer at the same step each time.
        #[cfg(test)]
        ask();
        #[cfg(not(test))]
        std::thread::spawn(ask);
        self.asking = Some(Asking {
            names: asked,
            answer: rx,
        });
    }

    fn exchange(&mut self, path: &RelativePath) -> Result<Left> {
        let Some(State::Intent { base, new, staged }) =
            self.entries.get(path).map(|entry| &entry.state)
        else {
            return Ok(Left::Nothing);
        };
        let place = self.base_dir.join(path);
        let how = match (base, new) {
            (_, None) => Move::Remove,
            // Only where there never was a file: one that is gone for a moment comes back.
            (None, Some(_)) => Move::Create,
            (Some(_), Some(_)) => Move::Exchange,
        };
        let name = staged.name;
        let done = sandbox::exchange_staged(&self.base_dir, name, &place, how);
        let is_done = done.map_err(|error| {
            let is_mounted = error.downcast_ref() == Some(&rustix::io::Errno::XDEV);
            error.context(if is_mounted {
                "it is on another disk than the shared folder, where TeamTypeV cannot write; what others change there does not reach this disk"
            } else {
                "could not write it"
            })
        })?;
        if !is_done {
            return Ok(Left::Exchange);
        }
        self.advance(path, Event::Exchanged);
        Ok(Left::Nothing)
    }

    /// Finds out whether an exchange happened, which was saved as intended. `Left::Nothing`: the
    /// state is `Clean`.
    fn settle(&mut self, path: &RelativePath) -> Result<Left> {
        let Some(State::Intent { staged, .. }) = self.entries.get(path).map(|entry| &entry.state)
        else {
            return Ok(Left::Nothing);
        };
        let name = staged.name;
        let (place, at) = self.look(path)?;
        let stage = sandbox::look_staged(&self.base_dir, name);
        ensure!(stage != Look::Unknown, "cannot tell what is staged for it");
        // Also a file that was to be made: it may have been there since.
        let (quiet, counts_at) = self.is_quiet(path, &place, at.changed_ns, true);
        let event = Event::Both {
            stage,
            place,
            quiet,
        };
        let (_, unsure, act) = self.advance(path, event);
        if act == Act::Wait {
            return Ok(Left::Until(counts_at));
        }
        if unsure {
            self.keep_versions(path, name);
        }
        Ok(Left::Nothing)
    }

    /// What is there; an error unless it is a file that can be read, or surely nothing.
    fn look(&mut self, path: &RelativePath) -> Result<(Look, sandbox::Place)> {
        let (look, at) =
            sandbox::look(&self.base_dir, &self.base_dir.join(path), &mut self.written);
        match look {
            Look::Unknown => bail!("cannot tell what is there"),
            // A new directory or link: nothing to share.
            Look::Strange { .. }
                if !self.entries.contains_key(path) && !self.doc.file_exists(path) =>
            {
                Ok((Look::Nothing, at))
            }
            Look::Strange { .. } => bail!("what is there is no file that can be read"),
            Look::Nothing
                if self.entries.get(path).is_some_and(|entry| {
                    at.is_elsewhere != entry.elsewhere && base_of(entry).is_some()
                }) =>
            {
                bail!("the disk it was on is not there")
            }
            _ => Ok((look, at)),
        }
    }

    /// See `is_quiet`; and when it is, if nothing changes until then.
    fn is_quiet(
        &mut self,
        path: &RelativePath,
        look: &Look,
        changed_ns: i128,
        had_file: bool,
    ) -> (bool, Instant) {
        let now = self.now;
        let Some(Pending { sighting, .. }) = self.pending.get_mut(path) else {
            return (false, now + QUIET);
        };
        let quiet = is_quiet(sighting, look, changed_ns, had_file, now);
        let at = sighting.as_ref().map_or(now, Sighting::counts_at);
        (quiet, at)
    }

    /// Takes steps until nothing is left to do, or only the exchange is, or to wait.
    fn prepare(&mut self, path: &RelativePath, joining: bool) -> Result<Left> {
        const MAX_STEPS: usize = 8;
        if matches!(self.entries.get(path), Some(entry) if matches!(entry.state, State::Intent { .. }))
        {
            // `settle` waits; a late write to a displaced file of the same name asked for a look.
            return Ok(Left::Until(self.now + QUIET));
        }
        ensure!(
            !self.suspects.contains_key(path),
            "it is not known yet what a power cut left of it"
        );
        let place = self.base_dir.join(path);
        for _ in 0..MAX_STEPS {
            let (look, at) = self.look(path)?;
            self.check_synced(path, &look, at);
            let entry = self.entries.get(path).unwrap_or(&Entry::NEW);
            let is_missing = look == Look::Nothing;
            let id = match look {
                Look::File { id, .. } => id,
                _ => 0,
            };
            // Then it needs no wait.
            let is_base = match (&look, base_of(entry)) {
                (Look::File { bytes, .. }, Some(base)) => bytes == base,
                (Look::Nothing, None) => !self.doc.file_exists(path),
                _ => false,
            };
            let had_file = base_of(entry).is_some();
            let (quiet, counts_at) = if is_base {
                (false, self.now)
            } else {
                self.is_quiet(path, &look, at.changed_ns, had_file)
            };
            let event = Event::Place {
                look,
                quiet,
                shared: shared(&self.doc, path),
                joining,
            };
            let (merge, _, act) = self.advance(path, event);
            if act == Act::Wait {
                return Ok(Left::Until(counts_at));
            }
            if let Some(pending) = self.pending.get_mut(path) {
                pending.sighting = None;
            }
            if let Some(entry) = self.entries.get_mut(path)
                && !is_missing
                && entry.elsewhere != at.is_elsewhere
            {
                entry.elsewhere = at.is_elsewhere;
                self.changed_entries.insert(path.clone());
            }
            let merged = merge.is_some();
            if let Some(merge) = merge {
                let from = (self.entries.get_mut(path)).and_then(|entry| entry.base_from.take());
                let from = self.take_in(path, merge, from);
                if let Some(entry) = self.entries.get_mut(path) {
                    entry.base_from = from;
                }
            }
            match act {
                Act::Nothing if merged => {}
                Act::Nothing => return Ok(Left::Nothing),
                Act::SetAside => self.set_aside(path)?,
                Act::Stage { new } => {
                    let name = rand::rng().random();
                    let id = match &new {
                        Some(bytes) => {
                            let id = sandbox::stage(&self.base_dir, name, bytes, &place)?;
                            let dir = self.base_dir.join(sandbox::STAGED_DIR);
                            let staged = dir.join(sandbox::staged_name(name));
                            self.written.add(id, &staged, bytes);
                            id
                        }
                        None => id,
                    };
                    let staged = Staged { name, id };
                    self.advance(path, Event::Staged { new, staged });
                    let heads = self.doc.get_heads();
                    if let Some(entry) = self.entries.get_mut(path) {
                        entry.new_from = Some(Origin::text_at(heads));
                    }
                    return Ok(Left::Exchange);
                }
                Act::Wait | Act::Exchange | Act::Watch { .. } => {}
            }
        }
        bail!("another program keeps changing it")
    }

    /// Takes one step in memory, and starts to watch what was taken out of its place.
    fn advance(&mut self, path: &RelativePath, event: Event) -> (Option<Merge>, bool, Act) {
        let Entry {
            state,
            elsewhere,
            base_from,
            new_from,
            synced_ns,
        } = self.entries.remove(path).unwrap_or(Entry::NEW);
        let is_look = matches!(event, Event::Place { .. });
        let is_both = matches!(event, Event::Both { .. });
        let (old, new) = match &state {
            State::Clean { base } => (base.clone(), None),
            State::Intent { base, new, .. } => (base.clone(), Some(new.clone())),
        };
        // Where a content of the old state came from.
        let from = |content: &Content| {
            if new.as_ref().is_some_and(|new| same(new, content)) {
                new_from.clone()
            } else {
                base_from.clone().filter(|_| same(&old, content))
            }
        };
        let step = step(state, event);
        let is_changed = !is_look && step.act != Act::Wait || step.merge.is_some();
        if is_changed {
            self.changed_entries.insert(path.clone());
            if is_look {
                self.save_soon();
            }
        }
        // An exchange that did not happen leaves the file as it was.
        let is_same = matches!(&step.state, State::Clean { base } | State::Intent { base, .. } if same(base, &old));
        let is_there = matches!(&step.state, State::Clean { base: Some(_) });
        let synced_ns = match synced_ns {
            _ if is_same => synced_ns,
            // Another program may have removed the file and made a new one.
            _ if is_look && is_there && !is_displaced(&self.displaced, path) => NAME_IF_DISPLACED,
            _ if is_look || !is_there || old.is_none() => UNSYNCED,
            1.. => NAME_SYNCED,
            _ => synced_ns,
        };
        if is_changed && synced_ns <= UNSYNCED && matches!(step.state, State::Clean { .. }) {
            self.mark_unsynced(path.clone());
        }
        if step.state != (State::Clean { base: None }) {
            let (State::Clean { base } | State::Intent { base, .. }) = &step.state;
            let entry = Entry {
                // The merge that is due says where the new base came from, and needs this one.
                base_from: if step.merge.is_some() {
                    base_from.clone()
                } else {
                    from(base)
                },
                new_from: new_from.clone(),
                state: step.state,
                elsewhere,
                synced_ns,
            };
            self.entries.insert(path.clone(), entry);
        }
        let act = if let Act::Watch { name, base } = step.act {
            let displaced = Displaced {
                path: path.clone(),
                from: from(&base),
                base,
            };
            let mut watching = Watching::new(displaced, self.now);
            // It has the text that was to be written: it was never exchanged.
            watching.is_unused =
                is_both && new.is_some_and(|new| same(&new, &watching.displaced.base));
            let sweep = if watching.is_unused {
                self.now
            } else {
                self.now + KEEP_CLOSED
            };
            self.next_sweep = Some(self.next_sweep.map_or(sweep, |at| at.min(sweep)));
            self.displaced.insert(name, watching);
            self.changed_displaced.insert(name);
            Act::Nothing
        } else {
            step.act
        };
        (step.merge, step.unsure, act)
    }

    /// Merges an outside change into the document in memory. `from`: of the base. Returns the same for
    /// the outside content, the next base.
    fn take_in(
        &mut self,
        path: &RelativePath,
        outside: Merge,
        from: Option<Origin>,
    ) -> Option<Origin> {
        let (before, merged) = merged_outside(&mut self.doc, path, outside, from);
        let Merged {
            content,
            copy,
            ours,
        } = merged;
        if let Some(copy) = copy {
            self.add_copy(path, copy);
        }
        if !same(&content, &before) {
            self.replace(path, content);
        }
        Some(Origin {
            changes: ours?,
            heads: self.doc.get_heads(),
        })
    }

    /// Gives the document the content that a merge made.
    fn replace(&mut self, path: &RelativePath, content: Content) {
        self.keep_text_before_loss(path, content.as_deref());
        let was_text = matches!(
            self.doc.current_file_content(path),
            Some(document::Content::String(_))
        );
        let delta = put(&mut self.doc, path, content.map(decoded));
        let change = match self.doc.current_file_content(path) {
            None => Outside::Removed,
            Some(document::Content::Bytes(_)) => Outside::MadeBytes,
            Some(document::Content::String(text)) => delta
                .filter(|_| was_text)
                .map_or_else(|| Outside::Made(text.clone()), Outside::Edited),
        };
        self.changes.push(Change::Outside(path.clone(), change));
    }

    /// `Step::unsure`: what is in the place of the file, and what was staged or displaced, get
    /// files of their own, unless the document has the same text.
    fn keep_versions(&mut self, path: &RelativePath, staged: u64) {
        let placed = self.entries.get(path).and_then(base_of);
        let staged = self
            .displaced
            .get(&staged)
            .and_then(|it| it.displaced.base.as_ref());
        let versions: Vec<_> = placed.into_iter().chain(staged).cloned().collect();
        for version in versions {
            if !version.is_empty() && shared(&self.doc, path).as_ref() != Some(&version) {
                self.add_copy(path, version);
            }
        }
        warn!(
            "TeamTypeV was stopped while it wrote {path}, and it cannot be told which text came after which. Every version has a file of its own next to it."
        );
    }

    fn add_copy(&mut self, path: &RelativePath, content: Vec<u8>) {
        let name = free_copy_names(&self.base_dir, &self.doc, path)
            .next()
            .expect("the names never end");
        self.put(&name, Some(decoded(content)));
    }

    /// See `trash`.
    fn keep_text_before_loss(&mut self, path: &RelativePath, new: Option<&[u8]>) {
        if let Some(document::Content::String(text)) = self.doc.current_file_content(path)
            && trash::mostly_replaced(text, &String::from_utf8_lossy(new.unwrap_or_default()))
        {
            let text = text.clone();
            self.keep_in_trash(path, &text);
        }
    }

    fn keep_in_trash(&mut self, path: &RelativePath, text: &str) {
        self.n_trashed += 1;
        trash::keep(&self.base_dir, path, text, self.n_trashed);
    }

    /// The user's own file, which a first join found, moves next to the shared one.
    fn set_aside(&self, path: &RelativePath) -> Result<()> {
        for copy in free_copy_names(&self.base_dir, &self.doc, path) {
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

/// Waits until each of these files, or that it is gone, is on the disk itself. Tells which are.
/// For each file as `Entry::synced_ns`; `None`: it did not work.
fn sync_files(base_dir: &Path, paths: &[RelativePath]) -> Vec<Option<i64>> {
    let done = |result: Result<i64>| match result {
        Err(error) if !sandbox::is_not_found(&error) => {
            debug!("Could not send a file to the disk: {error:#}");
            None
        }
        result => Some(result.unwrap_or(0)),
    };
    let sync = |path| sandbox::sync_file(base_dir, &base_dir.join(path)).map(synced_ns);
    let mut are_synced: Vec<_> = paths.iter().map(|path| done(sync(path))).collect();
    #[cfg(test)]
    for path in paths {
        sandbox::fault::note_synced(path, std::fs::read(base_dir.join(path)).ok());
    }
    let mut directories: HashMap<PathBuf, bool> = HashMap::new();
    for (path, synced) in paths.iter().zip(&mut are_synced) {
        let Some(directory) = base_dir.join(path).parent().map(Path::to_path_buf) else {
            continue;
        };
        let is_synced = *(directories.entry(directory)).or_insert_with_key(|directory| {
            done(sandbox::sync_directory(base_dir, directory).map(|()| 0)).is_some()
        });
        *synced = synced.filter(|_| is_synced);
    }
    are_synced
}

/// `Entry::synced_ns` for a file that last changed at `changed_ns`. Never 0.
fn synced_ns(changed_ns: i128) -> i64 {
    i64::try_from(changed_ns).map_or(1, |ns| ns.max(1))
}

/// Whether a file of this name was taken out of its place, and is still watched.
fn is_displaced(displaced: &HashMap<u64, Watching>, path: &RelativePath) -> bool {
    (displaced.values()).any(|watching| watching.displaced.path == *path)
}

/// Whether a power cut may have changed what is in the place of the file.
const fn is_unsure(entry: &Entry) -> bool {
    entry.synced_ns <= UNSYNCED || matches!(entry.state, State::Intent { .. })
}

const fn base_of(entry: &Entry) -> Option<&Vec<u8>> {
    match &entry.state {
        State::Clean { base } | State::Intent { base, .. } => base.as_ref(),
    }
}

fn unix_secs() -> i64 {
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH);
    now.map_or(0, |now| now.as_secs().cast_signed())
}

/// Whether a power cut can leave this of one of the known contents: blocks that did not reach the disk are
/// missing at the end, or zeros.
fn is_torn<'a>(
    bytes: &[u8],
    mut known: impl Iterator<Item = &'a (Content, Option<Origin>)>,
) -> bool {
    known.any(|(known, _)| {
        let of_known = known
            .iter()
            .flatten()
            .map(Some)
            .chain(std::iter::repeat(None));
        (bytes.iter().zip(of_known)).all(|(byte, known)| *byte == 0 || Some(byte) == known)
    })
}

/// What is in the place of a file after a power cut, or after someone was there since: see
/// `Files::check_after_power_cut`.
struct Judged {
    /// What it was before somebody changed it.
    base: (Content, Option<Origin>),
    /// It is one of the known contents.
    is_known: bool,
    /// What to keep in a file of its own.
    keep: Vec<Vec<u8>>,
    /// What to tell the user.
    what: Option<&'static str>,
}

/// `known`: the newest content that was to be in the place, older ones, and at last the document's.
/// `possible`: the ones of these that can be in the place now.
fn judge(
    found: Option<&Vec<u8>>,
    at: sandbox::Place,
    known: &[(Content, Option<Origin>)],
    possible: &[&(Content, Option<Origin>)],
    is_name_known: bool,
) -> Judged {
    let is_found = |content: &Content| content.as_ref() == found;
    let is_newest = |content: &Content| {
        let mut newest = known.first().into_iter().chain(known.last());
        newest.any(|(new, _)| same(new, content))
    };
    let mut all = possible.iter().copied().chain(known.last());
    let from = all.find(|(known, _)| is_found(known));
    if let Some((content, _)) = from
        // The older content that an undone exchange leaves was not written since.
        && (found.is_none() || is_newest(content) || !is_since_boot(at.written_ns))
    {
        return Judged {
            base: from.cloned().unwrap_or_default(),
            is_known: true,
            keep: vec![],
            what: None,
        };
    }
    let base = nearest(possible, known, found);
    let is_all_there = match (&base.0, found) {
        (Some(base), Some(found)) => has_all_of(found, base),
        (base, _) => base.is_none(),
    };
    let is_older = !is_newest(&base.0);
    let ours = known.last().and_then(|(ours, _)| ours.clone());
    let is_meant = match (found, &base.0, &ours) {
        (None, ..) => is_name_known,
        // It has some of the text that is newer than the nearest one: it comes from a version between
        // them that nobody knows any more, and that text would be there twice.
        (Some(found), Some(base), Some(ours))
            if is_older && distance(ours, found).1 < distance(base, found).1 =>
        {
            false
        }
        (Some(found), ..) => is_by_somebody(found, at, is_all_there, possible),
    };
    if from.is_some() || !is_meant {
        return Judged {
            base: (found.cloned(), from.and_then(|(_, from)| from.clone())),
            is_known: from.is_some(),
            keep: (found.cloned().into_iter())
                .filter(|found| !found.is_empty())
                .collect(),
            what: Some(
                "It is missing, or has another text, and nobody can tell whether somebody meant that. It gets the shared text",
            ),
        };
    }
    let keep = [
        ours.filter(|_| !is_all_there),
        found.cloned().filter(|_| is_older),
    ];
    let what = if !is_all_there {
        Some(
            "Somebody changed it since, and a part of the shared text is not in it any more. That is taken over",
        )
    } else if is_older {
        Some(
            "Somebody changed an older version of it since. That is taken over, with the shared text that is newer",
        )
    } else {
        None
    };
    Judged {
        base,
        is_known: false,
        keep: keep.into_iter().flatten().collect(),
        what,
    }
}

/// Whether something that happened to a file at this time (ns) happened since the computer was started.
fn is_since_boot(ns: i128) -> bool {
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH);
    let now = now.map_or(0, |now| now.as_nanos().cast_signed());
    // A time to come is of a wrong clock.
    store::boot_ns().is_some_and(|boot| boot < ns && ns <= now)
}

/// Whether what is there, which is no known content, is there because somebody meant it. Only what was
/// written before the computer was started can be torn. `is_all_there`: it has all that was there before.
fn is_by_somebody(
    found: &[u8],
    at: sandbox::Place,
    is_all_there: bool,
    possible: &[&(Content, Option<Origin>)],
) -> bool {
    let is_zeroed = |bytes: &[u8]| std::str::from_utf8(bytes).is_ok() && bytes.contains(&0);
    if is_zeroed(found)
        && !possible
            .iter()
            .any(|(known, _)| known.as_deref().is_some_and(is_zeroed))
    {
        // Somebody saved a torn text.
        return false;
    }
    // An older or torn file may have got another name, owner or permissions since; a file that was moved
    // here keeps the time when it was written.
    let is_moved_here = || is_all_there && !is_torn(found, possible.iter().copied());
    is_since_boot(at.changed_ns) && (is_since_boot(at.written_ns) || is_moved_here())
}

/// The content that somebody changed to `found`: the one with the least difference, of these the
/// one with the least new text, which else could be there twice, and of these the first. An empty file does not tell: the first.
fn nearest(
    possible: &[&(Content, Option<Origin>)],
    known: &[(Content, Option<Origin>)],
    found: Option<&Vec<u8>>,
) -> (Content, Option<Origin>) {
    let is_file = |it: &&(Content, _)| it.0.is_some();
    let mut there: Vec<_> = possible.iter().copied().filter(is_file).collect();
    if there.is_empty() {
        there = known.iter().filter(is_file).collect();
    }
    let nearest = there
        .into_iter()
        .min_by_key(|(known, _)| match (known, found) {
            (Some(known), Some(found)) if !found.is_empty() => distance(known, found),
            _ => (0, 0),
        });
    nearest.cloned().unwrap_or_default()
}

/// Not bytes: those of two characters can be nearly the same.
fn chars_of(bytes: &[u8]) -> Vec<char> {
    String::from_utf8_lossy(bytes).chars().collect()
}

/// How many characters are in only one of them, then how many only in `b`.
fn distance(a: &[u8], b: &[u8]) -> (usize, usize) {
    const LONGEST: Duration = Duration::from_secs(1);
    let (a, b) = (chars_of(a), chars_of(b));
    let until = Instant::now() + LONGEST;
    let ops = similar::capture_diff_slices_deadline(similar::Algorithm::Myers, &a, &b, Some(until));
    let ops = ops.iter().filter(|op| op.tag() != similar::DiffTag::Equal);
    ops.fold((0, 0), |(n, n_new), op| {
        let (gone, new) = (op.old_range().len(), op.new_range().len());
        (n + gone + new, n_new + new)
    })
}

/// Whether `bytes` came from `base` by insertions alone.
fn has_all_of(bytes: &[u8], base: &[u8]) -> bool {
    let mut chars = chars_of(bytes).into_iter();
    chars_of(base).into_iter().all(|c| chars.any(|it| it == c))
}

fn names_of(files: &[PathBuf]) -> String {
    let names = files.iter().filter_map(|file| file.file_name());
    let names: Vec<_> = names.map(|name| name.to_string_lossy()).collect();
    if names.is_empty() {
        "none, there was no text".to_string()
    } else {
        names.join(", ")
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
                sandbox::look(base_dir, &base_dir.join(copy), &mut Written::default()).0,
                Look::File { .. } | Look::Strange { .. }
            )
    })
}

/// What the document has for this file.
pub fn shared(doc: &Document, path: &RelativePath) -> Content {
    doc.current_file_content(path).map(|content| match content {
        document::Content::String(text) => text.clone().into_bytes(),
        document::Content::Bytes(bytes) => bytes.clone(),
    })
}

/// The part of `Files::take_in` that needs no disk: the shared content of the document, and what
/// merging the outside change into it makes.
fn merged_outside(
    doc: &mut Document,
    path: &RelativePath,
    outside: Merge,
    from: Option<Origin>,
) -> (Content, Merged) {
    let before = shared(doc, path);
    let since = from.and_then(|from| {
        let since = doc.changes_since(path, &from.heads)?;
        let mut all = OperationSeq::from(from.changes);
        let since = OperationSeq::from(since);
        // No changes at all have no length.
        all.retain(since.base_len().saturating_sub(all.target_len()) as u64);
        Some(all.compose(&since).ok()?.into())
    });
    let is_own = || doc.typed_here(path).unwrap_or_default();
    let merged = merge(outside, before.clone(), || since, is_own);
    (before, merged)
}

/// A file that was `base`, the document's text at `heads`, is `outside` now: the daemon's merge of
/// that into the document, for the simulation of editor sessions.
#[cfg(test)]
pub(crate) fn merge_file_into(
    doc: &mut Document,
    path: &RelativePath,
    base: &str,
    heads: Vec<ChangeHash>,
    outside: &str,
) {
    let merge = Merge {
        base: Some(base.as_bytes().to_vec()),
        outside: Some(outside.as_bytes().to_vec()),
    };
    let (before, merged) = merged_outside(doc, path, merge, Some(Origin::text_at(heads)));
    if !same(&merged.content, &before) {
        put(doc, path, merged.content.map(decoded));
    }
}

fn decoded(content: Vec<u8>) -> document::Content {
    match String::from_utf8(content) {
        Ok(text) => document::Content::String(text),
        Err(error) => document::Content::Bytes(error.into_bytes()),
    }
}

/// Makes `content` the document's content of the file; the edit, if it was and stays text.
fn put(
    doc: &mut Document,
    path: &RelativePath,
    content: Option<document::Content>,
) -> Option<TextDelta> {
    let was_bytes = matches!(
        doc.current_file_content(path),
        Some(document::Content::Bytes(_))
    );
    match content {
        None => doc.remove_file(path),
        Some(document::Content::String(text)) if !was_bytes => return doc.update_text(&text, path),
        Some(content) => doc.set_file(content, path),
    }
    None
}

#[derive(Debug, PartialEq, Eq)]
struct Merged {
    content: Content,
    /// The shared content, if it cannot be merged with the outside one: it gets a file of its own.
    copy: Content,
    /// What makes `content` of the outside text.
    ours: Option<TextDelta>,
}

/// Merges an outside change into the document's content `shared`, which was made from the same
/// base. All text that either side typed stays. What both put at the same place is there once if it is
/// the same, or whole lines that the other side has too and goes on after; when in doubt, twice. If
/// one side deleted the file and the other changed it, the changed one stays.
///
/// `ours`: what made `shared` of the base, if the document can tell: two texts cannot. If a person
/// cuts what is before and after a word and types there, a comparison may take the word for a new
/// one, and it came back when a program deleted it. `is_own`: see `Document::typed_here`.
fn merge(
    Merge { base, outside }: Merge,
    shared: Content,
    ours: impl FnOnce() -> Option<TextDelta>,
    is_own: impl FnOnce() -> Vec<bool>,
) -> Merged {
    // Both made the same change, for example Git took a peer's commit: it is one change.
    if same(&outside, &shared) || same(&base, &shared) {
        return Merged {
            content: outside,
            copy: None,
            ours: Some(TextDelta::default()),
        };
    }
    let (Some(outside), Some(shared)) = (&outside, &shared) else {
        return Merged {
            content: outside.or(shared),
            copy: None,
            ours: None,
        };
    };
    let texts = (
        std::str::from_utf8(base.as_deref().unwrap_or_default()),
        std::str::from_utf8(outside),
        std::str::from_utf8(shared),
    );
    if let (Ok(base), Ok(outside), Ok(shared)) = texts {
        let ours = ours()
            .filter(|ours| ours.apply_to(base).is_ok_and(|text| text == shared))
            .unwrap_or_else(|| checked_diff(base, shared).into());
        let base: Vec<char> = base.chars().collect();
        let ours = without_retyped(&base, replacements(&ours));
        let text: String = base.iter().collect();
        let theirs = replacements(&checked_diff(&text, outside).into());
        let (ours, theirs) = from_common_base(&base, &ours, &theirs, &is_own());
        let (ours, change) = OperationSeq::from(ours)
            .transform(&theirs.into())
            .expect("both are made from the same base");
        let text = TextDelta::from(change)
            .apply_to(shared)
            .expect("the transformed change fits the shared text");
        Merged {
            content: Some(text.into_bytes()),
            copy: None,
            ours: Some(ours.into()),
        }
    } else {
        Merged {
            content: Some(outside.clone()),
            copy: Some(shared.clone()),
            ours: None,
        }
    }
}

/// The same changes, but what was deleted and typed again, as when a whole text is replaced, stays.
fn without_retyped(base: &[char], changes: Vec<Replacement>) -> Vec<Replacement> {
    let mut all = vec![];
    for change in changes {
        if change.deleted == 0 || change.inserted.is_empty() {
            all.push(change);
            continue;
        }
        let old: String = base[change.at..][..change.deleted].iter().collect();
        let new: String = change.inserted.iter().collect();
        let parts = replacements(&checked_diff(&old, &new).into());
        all.extend(parts.into_iter().map(|part| Replacement {
            at: change.at + part.at,
            ..part
        }));
    }
    all
}

/// What both sides put at the same place.
struct Common {
    text: Vec<char>,
    /// What only our side has there: before each character of `text`, and after the last.
    ours: Vec<Vec<char>>,
    /// What only the other side has there, after `text`.
    theirs: Vec<char>,
}

/// Text that both sides put at the same place: the same, or whole lines after which one side goes
/// on (Git brought a peer's lines, for example, and the peer typed more; a part of a line is no
/// reason: `- a` may be another line than `- apple`). Also text that was typed here and with which the
/// other text begins: an editor that lost its daemon wrote the file itself. Text of others is never
/// taken for text of the outside for that reason, unless all is there. Spaces and line ends alone, with
/// which one side goes on, say nothing: both people may start a new line there.
fn common(ours: &[char], is_own: &[bool], theirs: &[char]) -> Option<Common> {
    let has_word = |text: &[char]| text.iter().any(|c| !c.is_whitespace());
    let goes_on = |long: &[char], short: &[char]| {
        long.starts_with(short)
            && (long.len() == short.len() || short.ends_with(&['\n']) && has_word(short))
    };
    let own: Vec<char> = (ours.iter().zip(is_own))
        .filter_map(|(c, is_own)| is_own.then_some(*c))
        .collect();
    // The first so many of both.
    let first = |n: usize| {
        let mut alone = vec![vec![]; n];
        alone.push(ours[n..].to_vec());
        Some(Common {
            text: ours[..n].to_vec(),
            ours: alone,
            theirs: theirs[n..].to_vec(),
        })
    };
    if goes_on(theirs, ours) || goes_on(ours, theirs) {
        return first(ours.len().min(theirs.len()));
    }
    let last_own = is_own.iter().rposition(|is_own| *is_own)?;
    if !has_word(&own) {
        return None;
    }
    if theirs.starts_with(ours) {
        return first(last_own + 1);
    }
    if !theirs.starts_with(&own) {
        return None;
    }
    let mut alone = vec![vec![]];
    for (c, is_own) in ours.iter().zip(is_own) {
        if *is_own {
            alone.push(vec![]);
        } else {
            alone.last_mut().expect("has one").push(*c);
        }
    }
    let theirs = theirs[own.len()..].to_vec();
    Some(Common {
        text: own,
        ours: alone,
        theirs,
    })
}

/// Both changes, made from a base that has what both sides put at the same place. `is_own`: for each
/// character of our side's text, whether it was typed here.
fn from_common_base(
    base: &[char],
    ours: &[Replacement],
    theirs: &[Replacement],
    is_own: &[bool],
) -> (TextDelta, TextDelta) {
    let mut is_used = vec![false; theirs.len()];
    // By the number of the change of ours, and of theirs.
    let (mut of_ours, mut of_theirs) = (HashMap::new(), HashMap::new());
    let mut shift = 0_isize;
    for (i, change) in ours.iter().enumerate() {
        let start = change.at.strict_add_signed(shift);
        shift += change.inserted.len().cast_signed() - change.deleted.cast_signed();
        if change.inserted.is_empty() {
            continue;
        }
        let is_own: Vec<bool> = (start..start + change.inserted.len())
            .map(|at| is_own.get(at).is_some_and(|is_own| *is_own))
            .collect();
        let found = (0..theirs.len())
            .filter(|j| !is_used[*j] && !theirs[*j].inserted.is_empty())
            .filter(|j| places(base, theirs, *j).contains(&change.at))
            .find_map(|j| {
                let theirs = moved(&theirs[j], change.at);
                Some((j, common(&change.inserted, &is_own, &theirs)?))
            });
        if let Some((j, common)) = found {
            is_used[j] = true;
            of_theirs.insert(j, (change.at, i));
            of_ours.insert(i, common);
        }
    }
    let insert = |delta: &mut TextDelta, text: &[char]| {
        delta.insert(&text.iter().collect::<String>());
    };
    let mut from_ours = TextDelta::default();
    let mut done = 0;
    for (i, change) in ours.iter().enumerate() {
        from_ours.retain(change.at - done);
        if let Some(common) = of_ours.get(&i) {
            for (n, text) in common.ours.iter().enumerate() {
                from_ours.retain(usize::from(n > 0));
                insert(&mut from_ours, text);
            }
        } else {
            insert(&mut from_ours, &change.inserted);
        }
        from_ours.delete(change.deleted);
        done = change.at + change.deleted;
    }
    from_ours.retain(base.len() - done);
    // An insertion may move away from the deletion.
    let mut steps: Vec<(usize, usize, Option<usize>)> = vec![];
    for (j, change) in theirs.iter().enumerate() {
        steps.push((of_theirs.get(&j).map_or(change.at, |it| it.0), j, None));
        steps.push((change.at, j, Some(change.deleted)));
    }
    steps.sort_by_key(|(at, ..)| *at);
    let mut from_theirs = TextDelta::default();
    let mut done = 0;
    for (at, j, deleted) in steps {
        from_theirs.retain(at - done);
        done = at + deleted.unwrap_or(0);
        if let Some(deleted) = deleted {
            from_theirs.delete(deleted);
        } else if let Some((_, i)) = of_theirs.get(&j) {
            let common = &of_ours[i];
            from_theirs.retain(common.text.len());
            insert(&mut from_theirs, &common.theirs);
        } else {
            insert(&mut from_theirs, &theirs[j].inserted);
        }
    }
    from_theirs.retain(base.len() - done);
    (from_ours, from_theirs)
}

/// A change of a text: at a place, some characters go and others come.
struct Replacement {
    at: usize,
    deleted: usize,
    inserted: Vec<char>,
}

fn replacements(delta: &TextDelta) -> Vec<Replacement> {
    let mut changes: Vec<Replacement> = vec![];
    let mut at = 0;
    for op in &delta.0 {
        let (deleted, inserted) = match op {
            TextOp::Retain(n) => {
                at += n;
                continue;
            }
            TextOp::Delete(n) => (*n, ""),
            TextOp::Insert(text) => (0, text.as_str()),
        };
        if changes
            .last()
            .is_none_or(|last| last.at + last.deleted != at)
        {
            changes.push(Replacement {
                at,
                deleted: 0,
                inserted: vec![],
            });
        }
        let change = changes.last_mut().expect("there is one");
        change.deleted += deleted;
        change.inserted.extend(inserted.chars());
        at += deleted;
    }
    changes
}

/// Where in the base the insertion could be as well, with the same result: `a b ` becomes `a b b `
/// by `b ` in 2 places, or by ` b`. Not beyond another change.
fn places(base: &[char], changes: &[Replacement], i: usize) -> std::ops::Range<usize> {
    let Replacement {
        at,
        deleted,
        inserted,
    } = &changes[i];
    if inserted.is_empty() {
        return *at..*at;
    }
    let least = i
        .checked_sub(1)
        .map_or(0, |i| changes[i].at + changes[i].deleted);
    let most = if *deleted > 0 {
        *at
    } else {
        changes.get(i + 1).map_or(base.len(), |next| next.at)
    };
    let n = inserted.len();
    let before = base[least..*at].iter().rev();
    let left = before
        .enumerate()
        .take_while(|(i, c)| **c == inserted[n - 1 - i % n])
        .count();
    let right = (base[*at..most].iter().enumerate())
        .take_while(|(i, c)| **c == inserted[i % n])
        .count();
    at - left..at + right + 1
}

/// What the insertion is at another one of its `places`.
fn moved(change: &Replacement, at: usize) -> Vec<char> {
    let mut text = change.inserted.clone();
    let n = text.len();
    if at < change.at {
        text.rotate_right((change.at - at) % n);
    } else {
        text.rotate_left((at - change.at) % n);
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::document::Content as Shared;
    use crate::sandbox::fault;
    use crate::store;
    use rand::{SeedableRng, rngs::StdRng};
    use std::cell::RefCell;
    use std::fs::{self, File};
    use std::io::{Seek, Write};
    use std::os::unix::fs::PermissionsExt;
    use std::rc::Rc;

    #[expect(clippy::unnecessary_wraps)]
    fn text(text: &str) -> Content {
        Some(text.as_bytes().to_vec())
    }

    fn open(dir: &Path, now: Instant) -> Files {
        Files::open(dir, now, "0011223344556677", None).expect("opens")
    }

    struct Folder {
        root: tempfile::TempDir,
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
            let files = open(&root.path().join("s"), now);
            Self {
                root,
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
            let result = files.reconcile(self.now, [self.path.clone()], joining);
            let wake_at = files.wake_at();
            assert!(wake_at.is_none_or(|at| at > self.now), "asks for the past");
            result
        }

        /// As far as right before the exchange.
        fn stage(&mut self) {
            let files = self.files.as_mut().expect("runs");
            files.now = self.now;
            files.mark(self.path.clone());
            let left = files.prepare(&self.path, false);
            assert!(matches!(left, Ok(Left::Exchange)));
            files.saved().expect("works");
        }

        fn lost_texts(&self) -> Vec<String> {
            let lost = self.lost().into_iter();
            lost.map(|file| fs::read_to_string(file).expect("text"))
                .collect()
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
            self.files = Some(open(&self.dir(), self.now));
        }

        fn shares(&mut self, text: &str) {
            let text = Shared::String(text.into());
            let path = self.path.clone();
            self.files().put(&path, Some(text));
        }

        fn shared(&self) -> Option<&Shared> {
            self.doc().current_file_content(&self.path)
        }

        fn doc(&self) -> &Document {
            self.files.as_ref().expect("runs").doc()
        }

        fn on_disk(&self) -> Option<String> {
            fs::read_to_string(self.file()).ok()
        }

        /// The document and the disk have this text, and there is no other file.
        fn assert_has(&self, text: &str, when: &str) {
            assert_eq!(self.shared(), Some(&Shared::String(text.into())), "{when}");
            assert_eq!(self.on_disk().as_deref(), Some(text), "{when}");
            assert_eq!(self.doc().files().len(), 1, "{when}");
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
        let same = |content| (content, None);
        for (base, outside, shared, merged) in [
            // One side changed.
            (text("a"), text("ab"), text("a"), same(text("ab"))),
            (text("a"), None, text("a"), same(None)),
            // Both made the same change, and one of them went on.
            (text("a"), text("ab"), text("ab"), same(text("ab"))),
            (
                text("foo\n"),
                text("bar\n"),
                text("bar\nx\n"),
                same(text("bar\nx\n")),
            ),
            (
                text("a\n"),
                text("a\nb\nc\n"),
                text("a\nb\n"),
                same(text("a\nb\nc\n")),
            ),
            // The start of a line may be another line.
            (
                text("a\n"),
                text("a\n- apple\n"),
                text("a\n- a\n"),
                same(text("a\n- a\n- apple\n")),
            ),
            (
                text(""),
                text("import os\n"),
                text("import os.path\n"),
                same(text("import os.path\nimport os\n")),
            ),
            (
                text(""),
                text("import os"),
                text("import os.path"),
                same(text("import os.pathimport os")),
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
                (Some(vec![0xff]), text("ab")),
            ),
            (
                text("a"),
                Some(vec![0xff]),
                text("a"),
                same(Some(vec![0xff])),
            ),
        ] {
            let label = format!("{base:?} {outside:?} {shared:?}");
            let got = merge(Merge { base, outside }, shared, || None, Vec::new);
            assert_eq!((got.content, got.copy), merged, "{label}");
        }
    }

    /// An editor's text was saved, then the daemon was killed; the editor wrote the file itself.
    #[test]
    fn a_merge_has_text_typed_here_once() {
        // In the shared text, `<` and `>` enclose what others typed, `[` and `]` what is older.
        for (base, outside, shared, merged) in [
            ("", "abc", "ab", "abc"),
            (
                "a word\n",
                "a wonderrd\n",
                "[a wo]nde[rd\n]",
                "a wonderrd\n",
            ),
            ("cat\n", "cute\n", "[c]u[t\n]", "cute\n"),
            ("hel", "hello", "[hel]l", "hello"),
            // Others typed next to it or in between, and the editor knew that or not.
            ("(\n)\n", "(\nabc)\n", "[(\n]<x\n>ab[)\n]", "(\nx\nabc)\n"),
            (
                "(\n)\n",
                "(\nx\nabc)\n",
                "[(\n]<x\n>ab[)\n]",
                "(\nx\nabc)\n",
            ),
            ("()", "(abc)", "[(]a<x>b[)]", "(axbc)"),
            ("()", "(axbc)", "[(]a<x>b[)]", "(axbc)"),
            ("()", "(abc)", "[(]ab<x>[)]", "(abxc)"),
            // Words that begin or end like the ones before and after them.
            ("v5 v6 ", "v5 w1 w2 v6 ", "[v5 ]w1 [v6 ]", "v5 w1 w2 v6 "),
            ("v5 w6 ", "v5 w1 w2 w6 ", "[v5 ]w1 [w6 ]", "v5 w1 w2 w6 "),
            // Text of others stays, even where the file seems to have it.
            ("()", "(abc)", "[(]<ab>[)]", "(ababc)"),
            ("a", "aab", "[a]<a>", "aaab"),
            // The file has something else.
            ("()", "(cab)", "[(]ab[)]", "(abcab)"),
            ("", "", "ab", "ab"),
        ] {
            let base_chars: Vec<char> = base.chars().collect();
            let (mut is_own, mut ours, mut at) = (vec![], TextDelta::default(), 0);
            let (mut is_old, mut is_others) = (false, false);
            for c in shared.chars() {
                match c {
                    '<' | '>' => is_others = c == '<',
                    '[' | ']' => is_old = c == '[',
                    _ if is_old => {
                        let mut rest = base_chars[at..].iter();
                        let n_gone = rest.position(|it| *it == c).expect("is old");
                        ours.delete(n_gone);
                        ours.retain(1);
                        at += n_gone + 1;
                        is_own.push(false);
                    }
                    _ => {
                        ours.insert(&c.to_string());
                        is_own.push(!is_others);
                    }
                }
            }
            ours.delete(base_chars.len() - at);
            let plain = |marked: &str| marked.replace(['<', '>', '[', ']'], "");
            let change = Merge {
                base: text(&plain(base)),
                outside: text(&plain(outside)),
            };
            let got = merge(change, text(&plain(shared)), || Some(ours), || is_own).content;
            let got = String::from_utf8(got.expect("text")).expect("text");
            assert_eq!(got, plain(merged), "{base:?} {outside:?} {shared:?}");
        }
    }

    /// An editor types and deletes while another program's change does not count yet, with a kill
    /// or without. Each character is another one, but for line ends: so it is known what must be there.
    /// Seen with the VS Code plugin: a deleted character came back, typed ones were there twice.
    #[test]
    fn an_editor_types_while_a_program_saves() {
        let mut rng = StdRng::seed_from_u64(5);
        for round in 0..400 {
            let end = ["\n", "\r\n"][round % 2];
            let mut folder = Folder::with(&"abcd\n\nefgh\nijkl\n".replace('\n', end));
            let path = folder.path.clone();
            let mut new = (0x4e00..).filter_map(char::from_u32);
            let (mut typed, mut deleted) = (vec![], vec![]);
            let mut n_ends = 4;
            // Text as pieces: a character or a line end.
            let pieces = |text: &str| -> Vec<String> {
                let text = text.replace(end, "\n");
                let pieces = text.chars().map(|c| match c {
                    '\n' => end.to_string(),
                    c => c.to_string(),
                });
                pieces.collect()
            };
            for _ in 0..3 {
                let mut steps = [0; 6].map(|_| rng.random_range(0..8));
                steps[rng.random_range(0..6)] = 9;
                for step in steps {
                    let now = if step == 9 {
                        folder.on_disk().expect("is there")
                    } else {
                        let text = shared(folder.doc(), &path).expect("is there");
                        String::from_utf8(text).expect("text")
                    };
                    let mut pieces = pieces(&now);
                    let at = rng.random_range(0..=pieces.len());
                    let before = pieces[..at].concat().chars().count();
                    let mut delta = TextDelta::default();
                    delta.retain(before);
                    let is_old = |piece: &String| piece.as_str() < "z";
                    // The program deletes no line end: the editor may do the same, and that is 1.
                    let is_gone = pieces.get(at).is_some_and(|piece| {
                        is_old(piece) && (step != 9 || piece != end) && rng.random_ratio(1, 2)
                    });
                    if is_gone {
                        let gone = pieces.remove(at);
                        delta.delete(gone.chars().count());
                        if gone == end {
                            n_ends -= 1;
                        } else {
                            deleted.push(gone);
                        }
                    }
                    if !is_gone || rng.random_ratio(1, 2) {
                        let c = new.next().expect("enough");
                        let text = match rng.random_range(0..4) {
                            0 => c.to_string(),
                            // Both may add a line end at one place: the program's has more.
                            3 if step != 9 => end.to_string(),
                            1 => format!("{c}{end}"),
                            _ => format!("{end}{c}"),
                        };
                        n_ends += text.matches(end).count();
                        if text.contains(c) {
                            typed.push(c.to_string());
                        }
                        delta.insert(&text);
                        pieces.insert(at, text);
                    }
                    println!("{round} {step} {delta} -> {:?}", pieces.concat());
                    if step == 9 {
                        fs::write(folder.file(), pieces.concat()).expect("written");
                    } else {
                        folder.files().edit(&path, &delta, None).expect("fits");
                    }
                    folder.reconcile(false).expect("works");
                    if rng.random_ratio(1, 6) {
                        println!("restart");
                        folder.restart();
                    }
                }
                folder.settle();
                let text = folder.on_disk().expect("is there");
                folder.assert_has(&text, "settled");
                let count = |it: &str| text.matches(it).count();
                for old in 'a'..='l' {
                    let n = usize::from(!deleted.contains(&old.to_string()));
                    assert_eq!(count(&old.to_string()), n, "{round}: {old} in {text:?}");
                }
                for new in &typed {
                    assert_eq!(count(new), 1, "{round}: {new} in {text:?}");
                }
                assert_eq!(count(end), n_ends, "{round}: line ends in {text:?}");
                assert_eq!(text.matches('\n').count(), n_ends, "{round}: {text:?}");
            }
        }
    }

    fn sync(files: &mut Files, peer: &mut Document, states: &mut (SyncState, SyncState)) {
        loop {
            let message = files.saved().expect("saves").message(&mut states.0);
            let answer = peer.generate_sync_message(&mut states.1);
            if message.is_none() && answer.is_none() {
                return;
            }
            if let Some(message) = message {
                peer.try_receive_sync_message_log_patches(message, &mut states.1)
                    .expect("fits");
            }
            if let Some(answer) = answer {
                files.receive(answer, &mut states.0).expect("fits");
            }
        }
    }

    /// Seen with Obsidian: 2 people type numbered words into 1 line, the daemon is killed, the file
    /// has the last saved word and 27 more.
    #[test]
    fn an_editor_saves_its_words_without_the_daemon() {
        fn sorted_words(text: &str) -> Vec<&str> {
            let mut words: Vec<_> = text.split_whitespace().collect();
            words.sort_unstable();
            words
        }
        let text_in = |doc: &Document, path: &RelativePath| -> String {
            String::from_utf8(shared(doc, path).expect("is there")).expect("text")
        };
        let mut rng = StdRng::seed_from_u64(4);
        for round in 0..60 {
            // The other person's words begin with another letter, or with the same.
            let letter = ["v", "w"][round % 2];
            let mut folder = Folder::with("");
            let path = folder.path.clone();
            let (mut peer, mut states) =
                (Document::default(), (SyncState::new(), SyncState::new()));
            let mut line = String::new();
            for n in 672..679 {
                sync(folder.files(), &mut peer, &mut states);
                let (mine, others) = (format!("w{n} "), format!("{letter}{} ", n - 400));
                peer.update_text(&format!("{line}{others}"), &path);
                sync(folder.files(), &mut peer, &mut states);
                let mut delta = TextDelta::default();
                delta.retain(line.len() + others.len());
                delta.insert(&mine);
                let is_new = folder.files().edit(&path, &delta, None);
                assert!(is_new.expect("fits"));
                line += &(others + &mine);
            }
            sync(folder.files(), &mut peer, &mut states);
            folder.settle();
            assert_eq!(folder.on_disk().as_ref(), Some(&line));

            let at = 5 * rng.random_range(1..=line.len() / 5);
            let (before, after) = line.split_at(at);
            let mut delta = TextDelta::default();
            delta.retain(at);
            delta.insert("w679 ");
            folder.files().edit(&path, &delta, None).expect("fits");
            sync(folder.files(), &mut peer, &mut states);
            // The other person types right before it, right after it, or a word further away.
            let text = text_in(&peer, &path);
            let (left, right) = text.split_at([at, at + 5, at - 5][round % 3]);
            peer.update_text(&format!("{left}{letter}300 {right}"), &path);
            sync(folder.files(), &mut peer, &mut states);
            assert_eq!(
                folder.on_disk().as_ref(),
                Some(&line),
                "killed before it writes"
            );
            folder.files = None;
            let more = (679..=706).fold(String::new(), |text, n| text + &format!("w{n} "));
            fs::write(folder.file(), format!("{before}{more}{after}")).expect("written");
            folder.restart();
            folder.settle();

            let text = text_in(folder.doc(), &path);
            let wanted = format!("{line}{more}{letter}300 ");
            assert_eq!(
                sorted_words(&text),
                sorted_words(&wanted),
                "{round}: {text}"
            );
            assert_eq!(folder.on_disk(), Some(text));
        }
    }

    /// A line end that was typed here is older than the change, though a peer, who did not know it,
    /// typed one with a lower number.
    #[test]
    fn a_line_after_unknown_lines_of_a_peer_keeps_its_end() {
        let mut folder = Folder::with("first\n");
        let path = folder.path.clone();
        folder.settle();
        let (mut peer, mut states) = (Document::default(), Default::default());
        sync(folder.files(), &mut peer, &mut states);
        // So that the text here is younger, and before the peer's.
        let other = Some(Shared::String("other\n".into()));
        folder.files().put(&RelativePath::new("other"), other);
        let mut own = String::from("first\n");
        for n in 0..20 {
            own = format!("{own}typed here {n}\n");
            folder.files().put(&path, Some(Shared::String(own.clone())));
        }
        folder.settle();
        peer.update_text("first\npeer\n", &path);
        sync(folder.files(), &mut peer, &mut states);
        // Before the file has the peer's line.
        let mut file = fs::OpenOptions::new()
            .append(true)
            .open(folder.file())
            .expect("is there");
        file.write_all(b"outside\n").expect("writes");
        folder.settle();
        let text = folder.on_disk().expect("is there");
        assert!(text.starts_with(&own), "the peer's line comes last: {text}");
        let mut last: Vec<&str> = text[own.len()..].lines().collect();
        last.sort_unstable();
        assert_eq!(last, ["outside", "peer"], "{text}");
        assert!(text.ends_with('\n'), "{text}");
    }

    /// Whatever the texts are: text of others is never lost, and text typed here is in the file.
    #[test]
    fn a_merge_never_drops_what_others_typed() {
        let mut rng = StdRng::seed_from_u64(3);
        let mut n_once = 0;
        for _ in 0..20_000 {
            let mut some = |max: usize| -> String {
                let n = rng.random_range(0..=max);
                std::iter::repeat_with(|| ['a', 'b', ' '][rng.random_range(0..3)])
                    .take(n)
                    .collect()
            };
            let (before, after) = (some(4), some(4));
            let (mine, more, peers) = (some(3), some(3), some(3));
            let shared = format!("{before}{mine}{peers}{after}");
            let n = |text: &str| text.chars().count();
            let mut ours = TextDelta::default();
            ours.retain(n(&before));
            ours.insert(&format!("{mine}{peers}"));
            let is_own = [(&before, false), (&mine, true), (&peers, false)];
            let is_own = is_own.map(|(text, is_own)| vec![is_own; n(text)]).concat();
            let change = Merge {
                base: text(&format!("{before}{after}")),
                outside: text(&format!("{before}{mine}{more}{after}")),
            };
            let label = format!("{before:?} {mine:?} {more:?} {peers:?} {after:?}");
            let merged = merge(change, text(&shared), || Some(ours), || is_own)
                .content
                .expect("text");
            let merged = String::from_utf8(merged).expect("text");
            let least = [&before, &mine, &more, &peers, &after].map(|it| n(it));
            let least = least.into_iter().sum::<usize>();
            n_once += u32::from(n(&merged) == least);
            // What both sides put there is there once, if it is the same.
            if n(&merged) < least {
                let is_equal = format!("{mine}{more}") == format!("{mine}{peers}") || more == peers;
                assert!(is_equal, "{label}: {merged:?}");
            }
        }
        println!("{n_once} of 20000 have everything once");
    }

    /// An edit that was applied, or that leaves a gap, changes nothing; the answer waits for the
    /// save.
    #[test]
    fn edits_come_in_order_without_gaps() {
        let mut folder = Folder::with("");
        let path = folder.path.clone();
        let mut delta = TextDelta::default();
        delta.insert("x");
        let edit = |folder: &mut Folder, n| {
            let result = folder.files().edit(&path, &delta, Some(("s", n)));
            let text = shared(folder.files().doc(), &path).expect("is there");
            (result.ok(), text.len())
        };
        assert_eq!(edit(&mut folder, 2), (None, 0));
        assert_eq!(edit(&mut folder, 1), (Some(true), 1));
        assert_eq!(edit(&mut folder, 1), (Some(false), 1));
        assert_eq!(edit(&mut folder, 3), (None, 1));
        assert_eq!(edit(&mut folder, 2), (Some(true), 2));
        assert_eq!(folder.files().applied("s"), Some(2));
        let mut far = TextDelta::default();
        far.retain(9);
        let none = RelativePath::new("none");
        folder
            .files()
            .edit(&path, &far, Some(("s", 3)))
            .expect_err("does not fit");
        folder
            .files()
            .edit(&none, &delta, Some(("s", 3)))
            .expect_err("no file");
        assert_eq!(edit(&mut folder, 3), (Some(true), 3), "the number is free");
        for is_forgotten in [false, true] {
            if is_forgotten {
                folder.files().forget_session("s");
            }
            folder.files().saved().expect("saves");
            folder.restart();
            let last = (!is_forgotten).then_some(3);
            assert_eq!(folder.files().applied("s"), last, "after a restart");
        }
    }

    /// Prints what a merge asks: `cargo test -- --ignored cost_of_asking --nocapture`.
    #[test]
    #[ignore = "a measurement"]
    fn cost_of_asking_the_document() {
        let mut folder = Folder::with(&"Äll 🧑‍🌾 work and no play\n".repeat(50_000));
        let path = folder.path.clone();
        let start = Instant::now();
        let own = folder.files().doc().typed_here(&path).expect("text");
        println!("{} characters: {:?}", own.len(), start.elapsed());
        let heads = folder.files().doc.get_heads();
        let mut delta = TextDelta::default();
        delta.retain(500_000);
        delta.insert("new");
        folder.files().edit(&path, &delta, None).expect("fits");
        let start = Instant::now();
        let changes = folder.files().doc.changes_since(&path, &heads);
        println!("changes since: {:?}", start.elapsed());
        assert_eq!(changes.expect("known").0[..2], delta.0[..]);
        assert_eq!(
            own.len(),
            50_000 * "Äll 🧑‍🌾 work and no play\n".chars().count()
        );
        assert!(own.iter().all(|is_own| *is_own));
    }

    /// Both sides add whole lines at one place; a line may be the beginning of another one.
    #[test]
    fn a_merge_loses_no_line() {
        let mut rng = StdRng::seed_from_u64(2);
        for _ in 0..20_000 {
            let mut lines = |max| -> Vec<&str> {
                let n = rng.random_range(0..=max);
                let words = ["", "a", "ab", "a b", "b"];
                std::iter::repeat_with(|| words[rng.random_range(0..5)])
                    .take(n)
                    .collect()
            };
            let (before, ours, theirs, after) = (lines(2), lines(3), lines(3), lines(2));
            let whole = |new: &[&str]| -> String {
                let lines = before.iter().chain(new).chain(&after);
                let ended = lines.flat_map(|line| [*line, "\n"]);
                ended.collect()
            };
            let change = Merge {
                base: text(&whole(&[])),
                outside: text(&whole(&theirs)),
            };
            let merged = merge(change, text(&whole(&ours)), || None, Vec::new)
                .content
                .expect("a file");
            let merged = String::from_utf8(merged).expect("text");
            let count = |lines: &[&str], line: &str| lines.iter().filter(|it| **it == line).count();
            let merged_lines: Vec<_> = merged.lines().collect();
            for line in ours.iter().chain(&theirs) {
                let n = count(&ours, line).max(count(&theirs, line));
                let n = n + count(&before, line) + count(&after, line);
                assert!(
                    count(&merged_lines, line) >= n,
                    "{before:?} {after:?}: {ours:?} and {theirs:?} gave {merged:?}"
                );
            }
        }
    }

    /// Against a model that knows nothing of diffs: every character is another one, so what must
    /// be there follows from who typed and deleted what.
    #[test]
    fn a_merge_keeps_every_character_once_and_in_order() {
        let mut rng = StdRng::seed_from_u64(1);
        for round in 0..20_000 {
            // Each character is a line of its own, or all are one line.
            let is_lines = round % 2 == 0;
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
                // Only one of them goes on after what both typed, and only after whole lines.
                let (mut a, mut b) = (take(&mut ours, 4), take(&mut theirs, 4));
                if !both.is_empty() && !is_lines {
                    (a, b) = (String::new(), String::new());
                }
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
            let lines = |text: &str| -> String {
                let end = is_lines.then_some('\n');
                let ended = text.chars().flat_map(|c| [Some(c), end]);
                ended.flatten().collect()
            };
            let label = format!("{round}: {base:?} to {outside:?} outside and {shared:?} here");
            let change = Merge {
                base: text(&lines(&base)),
                outside: text(&lines(&outside)),
            };
            let Merged { content, copy, .. } =
                merge(change, text(&lines(&shared)), || None, Vec::new);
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

    /// Where the system does not tell which files are open, none goes, until there are too many.
    #[test]
    fn a_system_that_does_not_tell_what_is_open() {
        let mut folder = Folder::with("0\n");
        fault::tell_open(fault::Open::CannotTell);
        let mut log = File::options()
            .append(true)
            .open(folder.file())
            .expect("opened");
        folder.shares("1\n0\n");
        folder.reconcile(false).expect("works");
        folder.now += 10 * KEEP;
        folder.settle();
        log.write_all(b"late\n").expect("written");
        folder.settle();
        folder.assert_has("1\n0\nlate\n", "nothing is lost");
        for n in 0..MAX_DISPLACED + 5 {
            folder.shares(&format!("{n}\n"));
            folder.reconcile(false).expect("works");
            // A file that another program made, with the same text.
            let copy = folder.dir().join(".teamtypev/copy");
            fs::copy(folder.file(), &copy).expect("copied");
            fs::rename(copy, folder.file()).expect("moved");
        }
        folder.settle();
        assert!(folder.staged().len() > MAX_DISPLACED);
        folder.now += KEEP;
        folder.settle();
        assert!(folder.staged().len() <= MAX_DISPLACED);
    }

    /// What nobody has open to write goes at once; what somebody has open stays, also when the list of
    /// open files lacks it.
    #[test]
    #[cfg(target_os = "linux")]
    fn files_that_nobody_has_open_go_at_once() {
        let mut folder = Folder::with("0\n");
        fault::tell_open(fault::Open::Inodes(vec![]));
        for n in 0..5 {
            folder.shares(&format!("{n}\n1\n0\n"));
            folder.reconcile(false).expect("works");
            folder.on_disk().expect("somebody reads it");
            for wait in [SWEEP, SAVE_FILES] {
                folder.now += wait;
                folder.reconcile(false).expect("works");
            }
            assert_eq!(folder.staged().len(), 0, "write {n}");
        }
        let mut handle = File::options()
            .append(true)
            .open(folder.file())
            .expect("opened");
        folder.shares("5\n1\n0\n");
        folder.reconcile(false).expect("works");
        folder.now += 2 * KEEP;
        folder.settle();
        assert_eq!(folder.staged().len(), 1);
        handle.write_all(b"late\n").expect("written");
        folder.settle();
        folder.assert_has("5\n1\n0\nlate\n", "nothing is lost");
        drop(handle);
        folder.now += 2 * KEEP;
        folder.settle();
        assert_eq!(folder.staged().len(), 0);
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

    /// A program writes slowly into the file that it opened before the exchange. What the daemon
    /// reads on the way, also when it ends inside a character, neither counts nor makes it binary.
    #[test]
    fn a_displaced_file_half_written() {
        // It never rests, for longer than `MAX_BUSY`; or it rests on the way.
        for (pause, n_looks) in [(QUIET / 2, 1), (QUIET, 4)] {
            let mut folder = Folder::with("一二\n");
            let mut handle = File::options()
                .write(true)
                .open(folder.file())
                .expect("opened");
            folder.shares("peer\n一二\n");
            folder.reconcile(false).expect("works");
            // Most pieces end inside a character.
            let new = format!("{}\n", "一二三四".repeat(20));
            for piece in new.as_bytes().chunks(5) {
                handle.write_all(piece).expect("written");
                let so_far = handle.stream_position().expect("known");
                handle.set_len(so_far).expect("cut");
                for _ in 0..n_looks {
                    folder.now += pause;
                    folder.reconcile(false).expect("works");
                }
                let shared = folder.shared().cloned();
                assert!(matches!(shared, Some(Shared::String(_))), "{shared:?}");
            }
            drop(handle);
            folder.settle();
            folder.assert_has(&format!("peer\n{new}"), "once whole");
            assert_eq!(folder.files().doc().files().len(), 1, "no copy");
        }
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
                for (more, running) in [(false, false), (true, false), (false, true), (true, true)]
                {
                    let when = format!(
                        "exchanged {exchanged}, gone {gone}, more {more}, running {running}"
                    );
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
                    files.saved().expect("works");
                    folder.files = None;
                    if running {
                        folder.restart();
                    }
                    assert_eq!(folder.staged().len(), 1, "{when}");
                    for staged in folder.staged() {
                        let copy = folder.root.path().join("copy");
                        fs::copy(&staged, &copy).expect("copied");
                        fs::remove_file(&staged).expect("removed");
                        if !gone {
                            fs::rename(copy, staged).expect("renamed");
                        }
                    }
                    if !running {
                        folder.restart();
                    }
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
            let copy = folder
                .dir()
                .join(folder.doc().conflict_copy(&folder.path, n));
            assert_eq!(fs::read_to_string(copy).expect("kept"), text);
        }
    }

    /// The computer loses power right after a write: what was not on the disk itself may be older, cut
    /// off, or gone, and an exchange may be undone. Nobody meant that.
    #[test]
    fn a_power_cut_after_a_write() {
        const OLD: &str = "old text\n";
        const NEW: &str = "old and new text\n";
        let there = [
            (Some(""), Some("")),
            (Some(NEW), None),
            (Some("old and\0\0\0"), Some(OLD)),
            // The exchange did not reach the disk; nor did a part of it.
            (Some(OLD), Some(NEW)),
            (Some(OLD), Some("old an")),
            (Some(NEW), Some(NEW)),
        ];
        for is_done in [false, true] {
            for (place, staged) in there {
                let mut folder = Folder::with(OLD);
                folder.now += SYNC_AFTER;
                folder.settle();
                folder.shares(NEW);
                if is_done {
                    folder.reconcile(false).expect("works");
                } else {
                    folder.stage();
                }
                folder.files = None;
                let of_staged = folder.staged().remove(0);
                for (file, text) in [(folder.file(), place), (of_staged, staged)] {
                    match text {
                        Some(text) => fs::write(file, text).expect("written"),
                        None => fs::remove_file(file).expect("removed"),
                    }
                }
                store::boot_again();
                folder.restart();
                folder.settle();
                folder.now += 2 * KEEP;
                folder.settle();
                let when = format!("{is_done} {place:?} {staged:?}");
                folder.assert_has(NEW, &when);
                assert_eq!(folder.staged(), Vec::<PathBuf>::new(), "{when}");
                // Maybe the user cut it off.
                let is_known = |text: &&str| ["", OLD, NEW].contains(text);
                let lost: Vec<_> = place.into_iter().filter(|text| !is_known(text)).collect();
                assert_eq!(folder.lost_texts(), lost, "{when}");
            }
        }
    }

    /// A new file can be missing after a power cut, and a file torn by it can change its permissions
    /// before the daemon runs again: neither takes text away from others.
    #[test]
    fn a_power_cut_after_a_new_file() {
        for torn in [None, Some(""), Some("one\n"), Some("one\n\0\0\0\0")] {
            let mut folder = Folder::with("");
            fs::remove_file(folder.file()).expect("removed");
            folder.settle();
            folder.shares("one\ntwo\n");
            for _ in 0..2 {
                folder.now += QUIET_WITHOUT_TEXT;
                folder.reconcile(false).expect("works");
            }
            assert_eq!(folder.on_disk().as_deref(), Some("one\ntwo\n"));
            folder.files = None;
            match torn {
                Some(torn) => fs::write(folder.file(), torn).expect("written"),
                None => fs::remove_file(folder.file()).expect("removed"),
            }
            store::boot_again();
            if torn.is_some() {
                let permissions = fs::Permissions::from_mode(0o600);
                fs::set_permissions(folder.file(), permissions).expect("set");
            }
            folder.restart();
            folder.settle();
            folder.assert_has("one\ntwo\n", &format!("{torn:?}"));
            let lost: Vec<_> = torn.into_iter().filter(|torn| !torn.is_empty()).collect();
            assert_eq!(folder.lost_texts(), lost);
        }
    }

    /// The daemon was killed, the computer started again, and the user changed the file: that counts as
    /// always. What goes with it may be what a power cut took, so a copy stays.
    #[test]
    fn a_change_since_the_computer_was_started() {
        const OLD: &str = "one\ntwo\nthree\nfour\n";
        const NEW: &str = "typed\none\ntwo\nthree\nfour\n";
        let all = [
            (Some("typed\none\ntwo\nthree\nfour\nuser\n"), false),
            (Some("typed\none\nuser\ntwo\nthree\nfour\n"), false),
            (Some("typed\none\ntwo user\nfour\n"), true),
            (Some("typed\none\ntwo\n"), true),
            // Just what the daemon wrote last.
            (Some(OLD), true),
            (Some(""), true),
            (None, true),
        ];
        for (text, is_less) in all {
            for is_moved in [false, true] {
                let mut folder = Folder::with(OLD);
                folder.shares(NEW);
                folder.reconcile(false).expect("works");
                folder.files = None;
                store::boot_again();
                let new = folder.root.path().join("new");
                if let Some(text) = text {
                    fs::write(&new, text).expect("written");
                    if is_moved {
                        let new = File::options().write(true).open(&new).expect("opened");
                        new.set_modified(SystemTime::UNIX_EPOCH).expect("set");
                    }
                    fs::rename(&new, folder.file()).expect("renamed");
                } else {
                    fs::remove_file(folder.file()).expect("removed");
                }
                folder.restart();
                folder.settle();
                let when = format!("{text:?} {is_moved}");
                if is_less && is_moved && text.is_some() {
                    // Or it is torn or older, and something touched it.
                    folder.assert_has(NEW, &when);
                    assert_eq!(folder.lost().len(), usize::from(text != Some("")), "{when}");
                    continue;
                }
                match text {
                    Some(text) => folder.assert_has(text, &when),
                    None => assert_eq!((folder.shared(), folder.on_disk()), (None, None)),
                }
                let lost: Vec<_> = is_less.then_some(NEW).into_iter().collect();
                assert_eq!(folder.lost_texts(), lost, "{when}");
            }
        }
    }

    /// The power cut undid an exchange, and the user typed on in the older file: what was written last
    /// is not deleted.
    #[test]
    fn a_change_to_a_file_that_a_power_cut_made_older() {
        // Also when what is staged does not tell which one it is.
        for staged in ["one\ntwo\n", "one\nt"] {
            let mut folder = Folder::with("one\n");
            folder.shares("one\ntwo\n");
            folder.reconcile(false).expect("works");
            folder.files = None;
            fs::write(folder.staged().remove(0), staged).expect("written");
            store::boot_again();
            fs::write(folder.file(), "user\none\n").expect("written");
            folder.restart();
            folder.settle();
            folder.assert_has("user\none\ntwo\n", staged);
            assert_eq!(folder.lost_texts(), ["user\none\n"]);
        }
    }

    /// The daemon was killed right after it made the file, and another program empties it to save it.
    #[test]
    fn a_save_right_after_the_file_was_made() {
        let mut folder = Folder::with("");
        fs::remove_file(folder.file()).expect("removed");
        folder.settle();
        folder.shares("one\n");
        folder.reconcile(false).expect("works");
        folder.now += QUIET;
        folder.reconcile(false).expect("works");
        assert_eq!(folder.on_disk().as_deref(), Some("one\n"));
        folder.files = None;
        fs::write(folder.file(), "").expect("written");
        folder.restart();
        for _ in 0..3 {
            folder.reconcile(false).expect("works");
            folder.now += QUIET;
        }
        assert_eq!(folder.shared(), Some(&Shared::String("one\n".into())));
    }

    /// Another program saved the file, the document has it, and then the power cut took it back.
    #[test]
    fn a_power_cut_after_another_programs_save() {
        let mut folder = Folder::with("one\ntwo\n");
        fs::write(folder.file(), "one\ntwo\nthree\n").expect("written");
        folder.reconcile(false).expect("works");
        folder.now += QUIET;
        folder.reconcile(false).expect("works");
        folder.files = None;
        fs::write(folder.file(), "").expect("written");
        store::boot_again();
        folder.restart();
        folder.settle();
        folder.assert_has("one\ntwo\nthree\n", "nobody deleted it");
    }

    /// Also while no daemon ran. The document has the text and sees no change, but this file is not the
    /// one that went to the disk itself.
    #[test]
    fn a_power_cut_after_another_program_wrote_the_same_again() {
        for (is_running, left) in [(true, ""), (false, ""), (true, "one\n")] {
            let mut folder = Folder::with("one\ntwo\n");
            folder.now += SYNC_AFTER;
            folder.settle();
            if !is_running {
                folder.files = None;
            }
            fs::write(folder.file(), "one\ntwo\n").expect("written");
            if !is_running {
                folder.restart();
            }
            folder.reconcile(false).expect("works");
            folder.now += SWEEP;
            folder.reconcile(false).expect("works");
            folder.files = None;
            fs::write(folder.file(), left).expect("written");
            store::boot_again();
            folder.restart();
            folder.settle();
            folder.assert_has("one\ntwo\n", &format!("{is_running} {left:?}"));
        }
    }

    /// What the user changed while no daemon ran: merged, if the file was on the disk itself before, or
    /// the computer runs on; else nobody can tell it from what a power cut left, and it is kept.
    #[test]
    fn a_change_between_two_starts_of_the_computer() {
        for (is_synced, is_same_boot) in [(true, false), (false, true), (false, false)] {
            for ends_in_order in [false, true] {
                let mut folder = Folder::with("one\ntwo\n");
                folder.shares("zero\none\ntwo\n");
                folder.reconcile(false).expect("works");
                if is_synced && !ends_in_order {
                    folder.now += SYNC_AFTER;
                    folder.settle();
                }
                if is_synced && ends_in_order {
                    folder.files().sync_all().expect("works");
                }
                folder.files = None;
                fs::write(folder.file(), "zero\none\ntwo\nuser\n").expect("written");
                if !is_same_boot {
                    store::boot_again();
                }
                folder.restart();
                folder.settle();
                let when = format!("{is_synced} {is_same_boot} {ends_in_order}");
                if is_synced || is_same_boot {
                    folder.assert_has("zero\none\ntwo\nuser\n", &when);
                    assert_eq!(folder.lost_texts(), Vec::<String>::new(), "{when}");
                } else {
                    folder.assert_has("zero\none\ntwo\n", &when);
                    assert_eq!(folder.lost_texts(), ["zero\none\ntwo\nuser\n"], "{when}");
                }
                // Once it is known what is there, only the next power cut raises doubts.
                folder.files = None;
                fs::write(folder.file(), "later\n").expect("written");
                folder.restart();
                folder.settle();
                folder.assert_has("later\n", &when);
            }
        }
    }

    /// Nothing else happens any more: the daemon wakes up for it.
    #[test]
    fn a_file_that_rests_goes_to_the_disk_itself() {
        let mut folder = Folder::with("one\n");
        fs::write(folder.file(), "one\ntwo\n").expect("written");
        folder.reconcile(false).expect("works");
        let until = folder.now + 2 * SYNC_AFTER;
        while let Some(at) = folder.files().wake_at().filter(|at| *at < until) {
            folder.now = at;
            folder.reconcile(false).expect("works");
        }
        folder.assert_has("one\ntwo\n", "at rest");
        let path = folder.path.clone();
        assert!(folder.files().entries[&path].synced_ns > UNSYNCED);
    }

    /// Typing for long in a big file: neither the store nor what is written to it grows with the file.
    #[test]
    fn the_store_has_no_text_twice() {
        let text = "a line of text\n".repeat(70_000);
        let mut folder = Folder::with(&text);
        let size = |folder: &Folder| -> u64 {
            let dir = fs::read_dir(folder.dir().join(sandbox::STORE_DIR)).expect("there");
            let sizes = dir.map(|file| file.and_then(|file| file.metadata()).expect("there").len());
            sizes.sum()
        };
        let before = size(&folder);
        for n in 0..60 {
            folder.now += Duration::from_millis(100);
            folder.shares(&format!("{text}{}", "x".repeat(n)));
            folder.reconcile(false).expect("works");
        }
        let after = size(&folder);
        assert!(before < 1_000_000 && after < 1_500_000, "{before} {after}");
        folder.restart();
        folder.settle();
        assert_eq!(
            folder.on_disk().map(|text| text.len()),
            Some(text.len() + 59)
        );
    }

    /// While it waits to find out whether an exchange happened, a late write to an older file of the
    /// same name is merged: the wait goes on after that.
    #[test]
    fn a_late_write_while_an_exchange_is_unsettled() {
        let mut folder = Folder::with("base\n");
        let mut old = File::options()
            .append(true)
            .open(folder.file())
            .expect("opened");
        folder.shares("base\npeer\n");
        folder.reconcile(false).expect("works");
        let displaced = folder.staged();
        folder.shares("base\npeer\nmore\n");
        folder.stage();
        let mut staged = folder.staged();
        staged.retain(|file| !displaced.contains(file));
        for (file, text) in [(staged.remove(0), "one\n"), (folder.file(), "two\n")] {
            let new = folder.root.path().join("new");
            fs::write(&new, text).expect("written");
            fs::rename(new, file).expect("renamed");
        }
        old.write_all(b"late\n").expect("written");
        for n in 0..8 {
            // Never quiet, but for the older file.
            folder.now += QUIET / 2;
            fs::write(folder.file(), format!("{n}\n")).expect("written");
            let now = folder.now;
            let files = folder.files();
            files.reconcile(now, [], false).expect("works");
        }
        only_wake(&mut folder, Duration::from_secs(10));
        let path = folder.path.clone();
        let entry = &folder.files().entries[&path];
        assert!(matches!(entry.state, State::Clean { .. }), "{entry:?}");
        let shared = folder.shared().cloned();
        assert!(
            matches!(&shared, Some(Shared::String(text)) if text.contains("late") && text.contains("more")),
            "{shared:?}"
        );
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

    /// The store was damaged and removed: what was left may be the only copy of something, here of
    /// what another program wrote right before the exchange.
    #[test]
    fn a_new_store_keeps_what_the_last_one_left() {
        at_every_access(|n| {
            let mut folder = Folder::with("base\n");
            folder.shares("base\npeer\n");
            let file = folder.file();
            folder.arm(n, move || fs::write(file, "base\nuser\n").expect("written"));
            folder.reconcile(false).expect("works");
            let fired = fault::disarm();
            folder.files = None;
            for name in ["store", "store-wal", "store-shm"] {
                let _ = fs::remove_file(folder.dir().join(sandbox::STORE_DIR).join(name));
            }
            folder.restart();
            assert_eq!(folder.staged(), Vec::<PathBuf>::new());
            let kept = folder.lost().into_iter().chain([folder.file()]);
            let kept: Vec<_> = kept
                .map(|file| fs::read_to_string(file).expect("kept"))
                .collect();
            assert!(
                !fired || kept.iter().any(|text| text == "base\nuser\n"),
                "access {n}: {kept:?}"
            );
            fired
        });
    }

    /// Whenever a second daemon starts, it is refused, and takes nothing from the first.
    #[test]
    fn a_second_daemon_changes_nothing() {
        at_every_access(|n| {
            let mut folder = Folder::with("base\n");
            folder.shares("base\npeer\n");
            let dir = folder.dir();
            folder.arm(n, move || {
                Files::open(&dir, Instant::now(), "00", None).expect_err("there is one");
            });
            folder.reconcile(false).expect("works");
            let fired = fault::disarm();
            assert_eq!(folder.staged().len(), 1, "access {n}: the old file");
            folder.settle();
            folder.assert_has("base\npeer\n", &format!("access {n}"));
            folder.restart();
            folder.assert_has("base\npeer\n", &format!("access {n}, after a restart"));
            fired
        });
    }

    /// Someone removes the lock, so there are two: the first can save nothing from then on, so it
    /// answers nothing and writes nothing, and the second one's text stays.
    #[test]
    fn without_its_lock_the_first_of_two_daemons_stops() {
        let mut folder = Folder::with("base\n");
        fs::remove_file(folder.dir().join(sandbox::STORE_DIR).join("lock")).expect("removed");
        let mut second = open(&folder.dir(), folder.now);
        folder.shares("base\nfirst\n");
        folder.files().saved().expect_err("not the owner any more");
        folder.reconcile(false).expect_err("not the owner any more");
        assert_eq!(folder.on_disk().as_deref(), Some("base\n"));
        let path = folder.path.clone();
        second.put(&path, Some(Shared::String("base\nsecond\n".into())));
        second.reconcile(folder.now, [], false).expect("works");
        drop(second);
        folder.restart();
        folder.assert_has("base\nsecond\n", "the second one's");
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
            let copies = [1, 2].map(|n| {
                folder
                    .dir()
                    .join(folder.doc().conflict_copy(&folder.path, n))
            });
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
        files.saved().expect_err("no store");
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

    /// Someone deletes a file while it changes here, however little it is: the text goes for all, but
    /// for the trash. A deletion by someone who knew all of it leaves nothing there.
    #[test]
    fn text_typed_while_someone_deletes_its_file_is_kept_in_the_trash() {
        for is_changed in [true, false] {
            let mut folder = Folder::with("a\n");
            let (mut peer, mut states) = (Document::default(), Default::default());
            sync(folder.files(), &mut peer, &mut states);
            peer.remove_file(&folder.path);
            if is_changed {
                folder.shares("a\nb\n");
            }
            sync(folder.files(), &mut peer, &mut states);
            folder.settle();
            assert_eq!((folder.shared(), folder.on_disk()), (None, None));
            let trash = sandbox::list_dir(&folder.dir(), &folder.dir().join(".teamtypev/trash"));
            let trash = trash
                .iter()
                .map(|file| fs::read_to_string(file).expect("text"));
            let expected = if is_changed { vec!["a\nb\n"] } else { vec![] };
            assert_eq!(trash.collect::<Vec<_>>(), expected);
        }
    }

    #[test]
    fn a_file_asked_for_twice_is_exchanged_once() {
        let mut folder = Folder::with("one");
        folder.shares("one two");
        let (now, paths) = (folder.now, [folder.path.clone(), folder.path.clone()]);
        let files = folder.files.as_mut().expect("runs");
        files.reconcile(now, paths, false).expect("works");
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

    /// Whoever makes a new file: it has the same permissions.
    #[test]
    fn a_new_file_has_the_usual_permissions() {
        let mut folder = Folder::new();
        folder.shares("peer\n");
        folder.settle();
        let plain = folder.root.path().join("plain");
        fs::write(&plain, "").expect("written");
        let mode = |path: &Path| fs::metadata(path).expect("there").permissions().mode() & 0o7777;
        assert_eq!(mode(&folder.file()), mode(&plain));
    }

    /// Lets time pass; only `wake_at` calls. How many calls that were.
    fn only_wake(folder: &mut Folder, time: Duration) -> u32 {
        let end = folder.now + time;
        let mut n = 0;
        while let Some(at) = folder.files().wake_at().filter(|at| *at <= end) {
            assert!(at > folder.now || n == 0, "asks to be called at once");
            folder.now = folder.now.max(at);
            let now = folder.now;
            let _ = folder.files().reconcile(now, [], false);
            n += 1;
        }
        folder.now = end;
        n
    }

    /// Nobody can write into the directory for a while.
    #[test]
    fn a_failed_exchange_is_tried_again_and_leaves_one_file() {
        let mut folder = Folder::new();
        folder.path = RelativePath::new("d/f");
        fs::create_dir(folder.dir().join("d")).expect("made");
        fs::write(folder.file(), "a\n").expect("written");
        folder.settle();
        let dir = folder.dir().join("d");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o555)).expect("set");
        folder.shares("a\npeer\n");
        for n in 0..100 {
            folder.now += QUIET;
            // Typing goes on, so each time there is something else to stage.
            folder.shares(&format!("a\npeer {n}\n"));
            folder.reconcile(false).expect_err("cannot write");
            assert_eq!(folder.staged().len(), 1, "after call {n}");
        }
        let n = only_wake(&mut folder, Duration::from_secs(3600));
        assert!((60..100).contains(&n), "{n} calls in an hour");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o755)).expect("set");
        only_wake(&mut folder, MAX_PAUSE);
        assert_eq!(folder.on_disk().as_deref(), Some("a\npeer 99\n"));
    }

    /// Nothing can be staged for a while.
    #[test]
    fn a_failed_staging_is_tried_again() {
        let mut folder = Folder::with("a\n");
        let dir = folder.dir().join(sandbox::STAGED_DIR);
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o555)).expect("set");
        folder.shares("a\npeer\n");
        folder.reconcile(false).expect_err("cannot write");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o755)).expect("set");
        only_wake(&mut folder, MAX_PAUSE);
        assert_eq!(folder.on_disk().as_deref(), Some("a\npeer\n"));
    }

    #[test]
    fn a_link_in_the_place_of_a_file_keeps_nobody_busy() {
        let mut folder = Folder::with("hello\n");
        fs::write(folder.file(), "hello\nx\n").expect("written");
        folder.reconcile(false).expect("works");
        fs::remove_file(folder.file()).expect("removed");
        std::os::unix::fs::symlink("elsewhere", folder.file()).expect("linked");
        folder.now += QUIET_WITHOUT_TEXT;
        let n = only_wake(&mut folder, Duration::from_secs(3600));
        assert!((60..100).contains(&n), "{n} calls in an hour");
        fs::remove_file(folder.file()).expect("removed");
        fs::write(folder.file(), "hello\nback\n").expect("written");
        only_wake(&mut folder, MAX_PAUSE + QUIET);
        folder.assert_has("hello\nback\n", "no watcher told of it");
    }

    #[test]
    fn a_store_that_is_gone_keeps_nobody_busy() {
        let mut folder = Folder::with("hello\n");
        // The file was written once, so the old one is watched.
        folder.shares("hello\npeer\n");
        folder.reconcile(false).expect("works");
        fs::remove_file(folder.dir().join(".teamtypev/doc/store-wal")).expect("removed");
        folder.shares("hello\npeer\nmore\n");
        folder.now += QUIET_WITHOUT_TEXT;
        folder.reconcile(false).expect_err("no store");
        let n = only_wake(&mut folder, Duration::from_secs(3600));
        assert!((720..760).contains(&n), "{n} calls in an hour");
    }

    /// Git runs, or anything else keeps the caller from calling; when it calls again, a program is
    /// between two writes of one save.
    #[test]
    fn one_look_after_a_pause_does_not_count() {
        let mut folder = Folder::with("one\ntwo\nthree\n");
        fs::write(folder.file(), "one!\ntwo\nthree\n").expect("written");
        folder.reconcile(false).expect("works");
        folder.now += Duration::from_secs(10);
        fs::write(folder.file(), "one!\n").expect("written");
        folder.reconcile(false).expect("works");
        assert_eq!(
            folder.shared(),
            Some(&Shared::String("one\ntwo\nthree\n".into())),
            "half a save"
        );
    }

    /// Two equal looks with a long pause between them count: the file did not change in between, as
    /// its time tells. To start anew then would never end in a folder that takes longer to look
    /// through than the longest pause allowed.
    #[test]
    fn slow_calls_come_to_an_end() {
        let mut folder = Folder::with("one\n");
        fs::write(folder.file(), "one!\n").expect("written");
        for _ in 0..3 {
            folder.reconcile(false).expect("works");
            folder.now += 10 * QUIET_WITHOUT_TEXT;
        }
        folder.assert_has("one!\n", "merged");
    }

    /// Whatever the caller does with the document, the store has all of it.
    #[test]
    fn saving_the_document_elsewhere_loses_nothing() {
        let mut folder = Folder::with("a\n");
        folder.shares("a\npeer\n");
        // Moves the cursor that `Document::save_incremental` saves from.
        drop(folder.files().doc.save_incremental());
        folder.files().saved().expect("works");
        folder.restart();
        folder.settle();
        folder.assert_has("a\npeer\n", "after a restart");
    }

    /// Editors get what outside programs and peers changed, once, in order, and only when it is saved.
    #[test]
    fn editors_get_the_changes_of_others_in_order() {
        let mut folder = Folder::with("a\n");
        drop(folder.files().changes());
        fs::write(folder.file(), "a\nb\n").expect("written");
        folder.settle();
        let (mut peer, mut to_peer, mut to_us) =
            (Document::default(), SyncState::new(), SyncState::new());
        for _ in 0..10 {
            let message = folder.files().saved().expect("works").message(&mut to_peer);
            if let Some(message) = message {
                drop(peer.receive_sync_message_log_patches(message, &mut to_us));
            }
            if peer.file_exists(&folder.path) {
                peer.update_text("a\nb\nc\n", &folder.path);
            }
            if let Some(message) = peer.generate_sync_message(&mut to_us) {
                let files = folder.files();
                files.receive(message, &mut to_peer).expect("fits");
            }
        }
        folder.settle();
        fs::remove_file(folder.file()).expect("removed");
        folder.settle();
        let mut changes = folder.files().changes();
        changes.retain(|it| !matches!(it, Change::Peer { patches, .. } if patches.is_empty()));
        assert!(
            matches!(
                &changes[..],
                [
                    Change::Outside(_, Outside::Edited(_)),
                    Change::Peer { .. },
                    Change::Outside(_, Outside::Removed)
                ]
            ),
            "{changes:?}"
        );
        let again = folder.files().changes();
        assert!(again.is_empty());
    }

    /// A deleted directory is named by its own name only.
    #[test]
    fn a_deleted_directory_stands_for_its_files() {
        let mut folder = Folder::new();
        folder.path = RelativePath::new("d/e/f");
        fs::create_dir_all(folder.dir().join("d/e")).expect("made");
        fs::write(folder.file(), "a\n").expect("written");
        folder.settle();
        fs::remove_dir_all(folder.dir().join("d")).expect("removed");
        let now = folder.now;
        let files = folder.files();
        files
            .reconcile(now, [RelativePath::new("d")], false)
            .expect("works");
        only_wake(&mut folder, QUIET_WITHOUT_TEXT);
        assert_eq!(folder.shared(), None);
    }

    /// Names that a peer chooses do not reach the disk outside of the folder, nor Git's files.
    #[test]
    fn excluded_paths_are_not_written() {
        let mut folder = Folder::new();
        for path in ["../out", ".git/config", ".teamtype/history"] {
            folder
                .files()
                .put(&RelativePath::new(path), Some(Shared::String("x".into())));
        }
        folder.settle();
        assert!(!folder.root.path().join("out").exists());
        assert!(!folder.dir().join(".git").exists());
        assert!(!folder.dir().join(".teamtype").exists());
    }

    /// `verification/inplace/check_file_mount.sh` runs it with `d` on another disk, then with `d`
    /// gone.
    #[test]
    #[ignore = "needs a mount"]
    fn a_folder_on_another_disk() {
        let dir = PathBuf::from(std::env::var_os("MOUNT_DIR").expect("the shared folder"));
        let path = RelativePath::new("d/f");
        let mut now = Instant::now();
        let mut files = open(&dir, now);
        let mut settle = |files: &mut Files| {
            let mut result = Ok(());
            for _ in 0..5 {
                now += QUIET_WITHOUT_TEXT;
                result = files.reconcile(now, [path.clone()], false);
            }
            result
        };
        if dir.join("d/f").exists() {
            settle(&mut files).expect("works");
            fs::write(dir.join("d/f"), "one\ntwo\n").expect("written");
            settle(&mut files).expect("outside changes arrive");
            files.put(&path, Some(Shared::String("one\ntwo\npeer\n".into())));
            let error = settle(&mut files).expect_err("cannot write").to_string();
            assert!(error.contains("d/f"), "{error}");
            fs::write(dir.join("d/f"), "zero\none\ntwo\n").expect("written");
            let _ = settle(&mut files);
            assert_eq!(sandbox::staged_names(&dir).expect("readable").len(), 1);
            files.saved().expect("works");
        } else {
            settle(&mut files).expect_err("the disk is gone");
        }
        let text = Shared::String("zero\none\ntwo\npeer\n".into());
        assert_eq!(files.doc().current_file_content(&path), Some(&text));
    }

    /// Loading added changes takes far more time and memory than loading a whole document: 28 s and
    /// 1.5 GB for 3000 files, which 1 save had added.
    #[test]
    fn a_big_change_is_saved_as_a_whole_document() {
        let folder = Folder::with("one\n");
        let mut files = folder.files.expect("runs");
        let big = "All work and no play makes Jack a dull boy.\n".repeat(20_000);
        // Automerge would compress repeated text.
        let big = big.chars().zip(0_u32..).map(|(char, n)| {
            let digit = n.wrapping_mul(2_654_435_761) >> 27;
            char::from_digit(digit, 36)
                .filter(|_| char != '\n')
                .unwrap_or(char)
        });
        let big = Shared::String(big.collect());
        files.put(&RelativePath::new("big"), Some(big));
        files.saved().expect("works");
        assert_eq!(files.store.n_added_bytes(), 0);
    }

    #[test]
    fn text_leaves_soon_after_saves_work_again() {
        let mut folder = Folder::with("one\n");
        let path = folder.path.clone();
        let two = Some(Shared::String("two\n".into()));
        folder.files().fail_saves = true;
        folder.files().put(&path, two);
        for _ in 0..60 {
            folder.now += Duration::from_secs(1);
            let now = folder.now;
            let _ = folder.files().reconcile(now, [], false);
        }
        folder.files().fail_saves = false;
        let now = folder.now;
        let at = folder.files().wake_at().expect("tries again");
        assert!(at > now && at <= now + MAX_SAVE_PAUSE);
        folder.now = at;
        folder.reconcile(false).expect("works");
        assert_eq!(folder.on_disk().as_deref(), Some("two\n"));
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
                let mut delta = TextDelta::default();
                delta.retain(content.chars().count() - 1);
                delta.insert(&content[content.len() - 1..]);
                let path = folder.path.clone();
                let from = Some(("editor", n as u64 + 1));
                let is_new = folder.files().edit(&path, &delta, from);
                assert!(is_new.expect("fits"));
                // 20 characters per second.
                folder.now += Duration::from_millis(50);
                let start = Instant::now();
                let files = folder.files.as_mut().expect("runs");
                files.saved().expect("works");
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
    }

    /// Prints what many files cost: `cargo test -- --ignored cost_of_many_files --nocapture`.
    #[test]
    #[ignore = "a measurement"]
    fn cost_of_many_files() {
        let mut folder = Folder::new();
        let paths: Vec<_> = (0..3000)
            .map(|n| RelativePath::new(&format!("d/{n}")))
            .collect();
        let text = "All work and no play makes Jack a dull boy.\n".repeat(32);
        for path in &paths {
            folder.files().put(path, Some(Shared::String(text.clone())));
        }
        // Encoding the text for the document takes longer; a joiner receives it encoded.
        folder.files().saved().expect("works");
        for (what, wait) in [
            ("first look", Duration::ZERO),
            ("write", QUIET),
            ("rescan", QUIET),
            ("rescan", QUIET),
        ] {
            folder.now += wait;
            let now = folder.now;
            let start = Instant::now();
            let result = folder.files().reconcile(now, paths.clone(), false);
            result.expect("works");
            println!("3000 files of 1.4 KB, {what}: {:?}", start.elapsed());
        }
        assert!(folder.dir().join("d/2999").exists());
        // 1000 displaced files: each write makes one.
        for n in 0..1100 {
            let text = Shared::String(format!("{n}\n"));
            folder.files().put(&paths[0], Some(text));
            folder.now += Duration::from_millis(50);
            let now = folder.now;
            folder.files().reconcile(now, [], false).expect("works");
        }
        let start = Instant::now();
        for _ in 0..50 {
            folder.now += SWEEP;
            let now = folder.now;
            folder.files().reconcile(now, [], false).expect("works");
        }
        println!(
            "sweep of {} displaced files: {:?}",
            folder.files().displaced.len(),
            start.elapsed() / 50
        );
    }
}
