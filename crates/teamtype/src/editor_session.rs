// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! One editor session, kept by `teamtypev client --session` for a plugin, as a pure state machine:
//! [`Client::step`] takes an [`Event`] and returns [`Action`]s. It touches no socket, file or clock;
//! `editor_session_shell` performs the actions, and `editor_session_sim_tests` drives it through
//! deaths and delays. Design: `docs/editor-session.md`.
//!
//! One editor session, kept by `teamtypev client`, so that no editor doubles, loses or tears
//! text when the daemon or the client dies.

use std::collections::{BTreeMap, VecDeque};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};

use operational_transform::{Operation, OperationSeq};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::editor_protocol::{EditorProtocolMessageFromEditor as ToDaemon, Version};
use dissimilar::Chunk;

use crate::ot::then;
use crate::types::{EditorTextDelta, EditorTextOp, Position, Range, kept_diff};

/// A journal is rewritten as 1 record once this much and 4 times the text was appended.
const REWRITE_AFTER_BYTES: usize = 64 * 1024;

/// More changes than this in 1 report go as 1.
const MAX_SPLICES: usize = 32;
/// How many past texts of a tab a journal remembers, for an editor that restores them; at most
/// about 200 KiB of it. An editor's backup that is older is kept as a copy.
const MAX_PAST: usize = 10_000;
/// The plugin knows this one by its words.
const TEXTS_DIFFER: &str = "the texts differ";
const TOO_OLD: &str = "update the TeamTypeV daemon: it cannot name edits";

/// In characters of the text before it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Splice {
    from: usize,
    n_deleted: usize,
    insert: String,
}

/// The daemon's changes of one `edit`: all in characters of the text before it, ascending.
pub type Patch = Vec<Splice>;

fn byte_at(text: &str, n_chars: usize) -> Option<usize> {
    let ends = text.char_indices().map(|(at, _)| at).chain([text.len()]);
    ends.into_iter().nth(n_chars)
}

impl Splice {
    fn apply(&self, text: &mut String) -> Result<(), Misfit> {
        let from = byte_at(text, self.from).ok_or(Misfit)?;
        let len = byte_at(&text[from..], self.n_deleted).ok_or(Misfit)?;
        text.replace_range(from..from + len, &self.insert);
        Ok(())
    }

    /// The one change from `old` to `new`. Where equal characters leave a choice, it is of whole
    /// words, each with what ends it, if one is: else another's word would end up with this one's
    /// space, and lose it with this one. Then it ends nearest the character `point` of `new`.
    pub(crate) fn between(old: &str, new: &str, point: Option<usize>) -> Self {
        let n_old = old.chars().count();
        let n_new = new.chars().count();
        let shorter = n_old.min(n_new);
        let mut prefix = old
            .chars()
            .zip(new.chars())
            .take_while(|(a, b)| a == b)
            .count();
        let mut suffix = old
            .chars()
            .rev()
            .zip(new.chars().rev())
            .take_while(|(a, b)| a == b)
            .count();
        if prefix + suffix > shorter {
            let wanted = point.map_or(0, |point| n_new.saturating_sub(point));
            let (least, most) = (shorter - prefix, suffix);
            let wanted = wanted.clamp(least, most);
            let (long, n_long) = if n_new > n_old {
                (new, n_new)
            } else {
                (old, n_old)
            };
            let long: Vec<char> = long.chars().collect();
            let n_changed = n_long - shorter;
            let is_of_words = |suffix: &usize| {
                let from = shorter - suffix;
                let ends_word = |at: usize| long[at].is_whitespace();
                n_changed > 0
                    && (from == 0 || ends_word(from - 1))
                    && ends_word(from + n_changed - 1)
            };
            let of_words = (least..=most).filter(is_of_words);
            suffix = (of_words.min_by_key(|suffix| suffix.abs_diff(wanted))).unwrap_or(wanted);
            prefix = shorter - suffix;
        }
        Self {
            from: prefix,
            n_deleted: n_old - prefix - suffix,
            insert: new
                .chars()
                .skip(prefix)
                .take(n_new - prefix - suffix)
                .collect(),
        }
    }

    /// The changes from `old` to `new`, each made for the text that the ones before it left. Never
    /// none: a report without a change is an empty one.
    fn all_between(old: &str, new: &str, point: Option<usize>) -> Vec<Self> {
        let mut splices: Vec<Self> = vec![];
        let (mut at, mut is_apart) = (0, true);
        for chunk in kept_diff(old, new) {
            let (text, is_insert) = match chunk {
                Chunk::Equal(text) => {
                    at += text.chars().count();
                    is_apart = true;
                    continue;
                }
                Chunk::Delete(text) => (text, false),
                Chunk::Insert(text) => (text, true),
            };
            if is_apart {
                splices.push(Self {
                    from: at,
                    n_deleted: 0,
                    insert: String::new(),
                });
                is_apart = false;
            }
            let splice = splices.last_mut().expect("just pushed");
            if is_insert {
                splice.insert.push_str(text);
            } else {
                splice.n_deleted += text.chars().count();
                at += text.chars().count();
            }
        }
        if splices.len() < 2 || splices.len() > MAX_SPLICES {
            return vec![Self::between(old, new, point)];
        }
        // From the end, the places of the others stay.
        splices.reverse();
        splices
    }

    fn is_empty(&self) -> bool {
        self.n_deleted == 0 && self.insert.is_empty()
    }

    /// As the daemon takes it, for the text `before` it.
    pub(crate) fn to_editor_delta(&self, before: &str) -> Result<EditorTextDelta, Misfit> {
        if self.is_empty() {
            return Ok(EditorTextDelta(vec![]));
        }
        let position = |at| Position::try_from_offset(at, before).map_err(|_| Misfit);
        Ok(EditorTextDelta(vec![EditorTextOp {
            range: Range {
                start: position(self.from)?,
                end: position(self.from + self.n_deleted)?,
            },
            replacement: self.insert.clone(),
        }]))
    }
}

/// In 1 pass over the text, however many splices.
fn apply_patch(patch: &Patch, text: &mut String) -> Result<(), Misfit> {
    let mut patched = String::with_capacity(text.len());
    let (mut rest, mut at) = (text.as_str(), 0);
    for splice in patch {
        let n_kept = splice.from.checked_sub(at).ok_or(Misfit)?;
        let (kept, from) = rest.split_at(byte_at(rest, n_kept).ok_or(Misfit)?);
        let n_bytes = byte_at(from, splice.n_deleted).ok_or(Misfit)?;
        patched.push_str(kept);
        patched.push_str(&splice.insert);
        rest = &from[n_bytes..];
        at = splice.from + splice.n_deleted;
    }
    patched.push_str(rest);
    *text = patched;
    Ok(())
}

/// As the plugin takes it, for the text `before` it. In 1 pass over the text.
fn to_delta(patch: &Patch, before: &str) -> Result<EditorTextDelta, Misfit> {
    let mut chars = before.chars();
    let (mut at, mut place) = (0, Position::default());
    let mut go_to = |wanted: usize| {
        while at < wanted {
            if chars.next().ok_or(Misfit)? == '\n' {
                (place.line, place.character) = (place.line + 1, 0);
            } else {
                place.character += 1;
            }
            at += 1;
        }
        Ok(place.clone())
    };
    let op = |splice: &Splice| {
        Ok(EditorTextOp {
            range: Range {
                start: go_to(splice.from)?,
                end: go_to(splice.from + splice.n_deleted)?,
            },
            replacement: splice.insert.clone(),
        })
    };
    let ops: Result<Vec<_>, Misfit> = patch.iter().map(op).collect();
    Ok(EditorTextDelta(ops?))
}

/// The daemon's patches for a plugin that has not answered the one before: they go as 1, so that
/// what waits grows with the text, not with their number. Nothing of it is journaled, as none of
/// it has left: a change of the plugin crosses it as any patch on its way, and the daemon sends it
/// again.
struct Waiting {
    /// The session and turn for which they were made: after another, they are nothing.
    session: Option<String>,
    turn: u64,
    /// Composed so that each has more patches in it than the next: composing all `n` patches then
    /// costs about `n log n`, and there are about `log n`.
    composed: Vec<(OperationSeq, u64)>,
    /// The text after the patches that were sent, and these.
    text: String,
}

impl Waiting {
    fn push(&mut self, patch: &Patch) -> Result<(), Misfit> {
        apply_patch(patch, &mut self.text)?;
        let (mut newest, mut n) = (to_operations(patch), 1);
        while self.composed.last().is_some_and(|(_, m)| *m <= n) {
            let (before, m) = self.composed.pop().ok_or(Misfit)?;
            (newest, n) = (then(before, &newest).ok_or(Misfit)?, n + m);
        }
        self.composed.push((newest, n));
        Ok(())
    }

    /// All as 1 patch, and how many they are.
    fn join(self) -> Result<(Patch, u64), Misfit> {
        let mut composed = self.composed.into_iter();
        let (mut all, mut n) = composed.next().ok_or(Misfit)?;
        for (next, m) in composed {
            (all, n) = (then(all, &next).ok_or(Misfit)?, n + m);
        }
        Ok((to_splices(&all), n))
    }
}

fn to_operations(patch: &Patch) -> OperationSeq {
    let mut operations = OperationSeq::default();
    let mut at = 0;
    for splice in patch {
        operations.retain((splice.from - at) as u64);
        operations.insert(&splice.insert);
        operations.delete(splice.n_deleted as u64);
        at = splice.from + splice.n_deleted;
    }
    operations
}

fn to_splices(operations: &OperationSeq) -> Patch {
    let mut splices = Patch::new();
    let (mut at, mut is_apart) = (0, true);
    for operation in operations.ops() {
        let (n_deleted, insert) = match operation {
            Operation::Retain(n) => {
                at += usize::try_from(*n).expect("a place in a text");
                is_apart = true;
                continue;
            }
            Operation::Insert(text) => (0, text.as_str()),
            Operation::Delete(n) => (usize::try_from(*n).expect("a place in a text"), ""),
        };
        if is_apart {
            splices.push(Splice {
                from: at,
                n_deleted: 0,
                insert: String::new(),
            });
            is_apart = false;
        }
        let splice = splices.last_mut().expect("just pushed");
        splice.insert.push_str(insert);
        splice.n_deleted += n_deleted;
        at += n_deleted;
    }
    splices
}

fn to_patch(delta: &EditorTextDelta, text: &str) -> Result<Patch, Misfit> {
    let splice = |op: &EditorTextOp| {
        let (from, n_deleted) = op.range.as_relative(text).map_err(|_| Misfit)?;
        let insert = op.replacement.clone();
        Ok(Splice {
            from,
            n_deleted,
            insert,
        })
    };
    delta.0.iter().map(splice).collect()
}

/// The version that the daemon's answer to `applied` tells, for `base`: it was saved for the text
/// after edit `n` and all patches sent since, of which the editor applied the first `since`.
fn version_of_base(answer: &Value, saved: &Saved) -> Option<Version> {
    let mut version: Version = serde_json::from_value(answer.get("version")?.clone()).ok()?;
    let since = usize::try_from(saved.since).ok()?;
    let is_of_base = answer["n"].as_u64() == Some(saved.folded) && since <= version.ahead.len();
    is_of_base.then(|| {
        version.ahead.drain(..since);
        version
    })
}

/// Something that does not fit what the client knows. It never guesses then.
#[derive(Debug, PartialEq, Eq)]
pub struct Misfit;

/// What happened in the editor's text.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum Entry {
    Typed(Splice),
    /// With the number of the daemon's patches in it.
    Patch(Patch, u64),
}

/// What the journal keeps of a tab: what it takes to go on after the client ended.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Saved {
    uri: String,
    /// The editor's process.
    pid: u32,
    /// The editor's text as of the last edit that the daemon answered.
    base: String,
    /// What happened after `base`. Never starts with a patch.
    log: VecDeque<Entry>,
    /// Patches sent to the plugin, neither applied nor crossed yet, each with the number of the
    /// daemon's patches in it.
    pending: VecDeque<(Patch, u64)>,
    /// Changes the plugin reported, and patches it applied.
    turn: u64,
    seen: u64,
    /// The last session that an `open` of this tab started.
    session: Option<String>,
    /// How many edits of `session` are in `base`.
    folded: u64,
    /// How many of the daemon's patches are in `base` after edit `folded`, or after the `open`.
    since: u64,
    /// Of which version of the document `base` is, if the daemon told.
    version: Option<Version>,
    /// The daemon answered an `open` of this tab.
    opened: bool,
    closing: bool,
    /// The editor may bring this text back after it ended, as it was at any earlier time: the
    /// journal stays until the tab is closed, with what leads back to earlier texts.
    #[serde(default)]
    restores: bool,
    /// [`digest`] of each earlier text, the newest last.
    #[serde(default)]
    past: VecDeque<u64>,
}

impl Saved {
    /// An editor that brings texts back reports before the daemon has the tab.
    fn is_journaled(&self) -> bool {
        self.opened || self.restores
    }
}

/// Tells texts apart. Another build may compute another one: then a copy is made where none was
/// needed.
fn digest(text: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    text.hash(&mut hasher);
    hasher.finish()
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Record {
    All(Box<Saved>),
    Typed {
        splice: Splice,
        turn: u64,
    },
    /// A patch goes to the plugin, made of this many of the daemon's.
    Forwarded(Patch, u64),
    Applied(u64),
    /// Of which version of the document `base` is.
    Based(Version),
    /// The document has the edits of the session up to this one.
    Folded(u64),
    Session(String),
    Opened,
    Closing,
    /// All since `base` as 1 change, for a daemon that refused one of them.
    Collapse,
}

/// A tab as its journal tells it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Journal {
    saved: Saved,
    /// The editor's text: `base` and `log`.
    text: String,
    /// The editor's text once it has applied all of `pending`, to which the daemon's next patch
    /// belongs. Kept, as applying all of them for each patch costs the square of their number
    /// while the editor is stopped.
    ahead: String,
}

impl Journal {
    /// # Errors
    ///
    /// When the records do not fit each other: the journal is not one of this program.
    pub fn read(records: impl IntoIterator<Item = Record>) -> Result<Self, Misfit> {
        let mut records = records.into_iter();
        let Some(Record::All(saved)) = records.next() else {
            return Err(Misfit);
        };
        let mut journal = Self::from_saved(*saved)?;
        for record in records {
            journal.apply(&record)?;
        }
        Ok(journal)
    }

    fn from_saved(saved: Saved) -> Result<Self, Misfit> {
        let mut text = saved.base.clone();
        for entry in &saved.log {
            match entry {
                Entry::Typed(splice) => splice.apply(&mut text)?,
                Entry::Patch(patch, _) => apply_patch(patch, &mut text)?,
            }
        }
        let mut ahead = text.clone();
        for (patch, _) in &saved.pending {
            apply_patch(patch, &mut ahead)?;
        }
        Ok(Self { saved, text, ahead })
    }

    #[must_use]
    pub fn pid(&self) -> u32 {
        self.saved.pid
    }

    #[must_use]
    pub fn uri(&self) -> &str {
        &self.saved.uri
    }

    fn n_typed(&self) -> u64 {
        let typed = self.saved.log.iter();
        typed.filter(|e| matches!(e, Entry::Typed(_))).count() as u64
    }

    /// The number of the last edit in this session.
    fn last_n(&self) -> u64 {
        self.saved.folded + self.n_typed()
    }

    fn apply(&mut self, record: &Record) -> Result<(), Misfit> {
        match record {
            Record::All(saved) => *self = Self::from_saved(Saved::clone(saved))?,
            Record::Typed { splice, turn } => {
                self.change_text(splice)?;
                self.saved.log.push_back(Entry::Typed(splice.clone()));
                self.drop_pending();
                self.saved.turn = *turn;
            }
            Record::Forwarded(patch, n) => {
                apply_patch(patch, &mut self.ahead)?;
                self.saved.pending.push_back((patch.clone(), *n));
            }
            Record::Applied(seen) => {
                while self.saved.seen < *seen {
                    let (patch, n) = self.saved.pending.pop_front().ok_or(Misfit)?;
                    self.keep_past();
                    apply_patch(&patch, &mut self.text)?;
                    self.saved.log.push_back(Entry::Patch(patch, n));
                    self.saved.seen += 1;
                }
            }
            Record::Folded(n) => {
                while self.saved.folded < *n {
                    let entry = self.saved.log.pop_front().ok_or(Misfit)?;
                    self.fold(entry)?;
                }
            }
            Record::Session(name) => {
                self.saved.session = Some(name.clone());
                (self.saved.folded, self.saved.since) = (0, 0);
            }
            Record::Based(version) => self.saved.version = Some(version.clone()),
            Record::Opened => self.saved.opened = true,
            Record::Closing => self.saved.closing = true,
            Record::Collapse => {
                let splice = Splice::between(&self.saved.base, &self.text, None);
                self.saved.log.clear();
                if !splice.is_empty() {
                    self.saved.log.push_back(Entry::Typed(splice));
                }
            }
        }
        // A patch before the first edit that the document may lack is in the document.
        while matches!(self.saved.log.front(), Some(Entry::Patch(..))) {
            let entry = self.saved.log.pop_front().ok_or(Misfit)?;
            self.fold(entry)?;
        }
        Ok(())
    }

    fn change_text(&mut self, splice: &Splice) -> Result<(), Misfit> {
        self.keep_past();
        splice.apply(&mut self.text)
    }

    /// The text that the editor has now is about to become an earlier one.
    fn keep_past(&mut self) {
        if self.saved.restores {
            self.saved.past.push_back(digest(&self.text));
            if self.saved.past.len() > MAX_PAST {
                self.saved.past.pop_front();
            }
        }
    }

    /// Whether the editor's `restored` text holds nothing that may be typing which never came
    /// here: the tab had it, and each of its characters is still there, in this order, so that
    /// nothing of it was removed since, or typed again unheard.
    fn holds_all_of(&self, restored: &str) -> bool {
        // With the patches that the editor may have applied and not said.
        let mut latest = self.text.clone();
        let is_latest = self
            .saved
            .pending
            .iter()
            .any(|(patch, _)| apply_patch(patch, &mut latest).is_ok() && latest == restored);
        let mut rest = self.text.chars();
        is_latest
            || self.text == restored
            || self.saved.past.contains(&digest(restored))
                && restored.chars().all(|c| rest.any(|d| d == c))
    }

    /// Whether the document has all that the editor typed.
    #[must_use]
    pub fn is_all_sent(&self) -> bool {
        self.n_typed() == 0
    }

    #[must_use]
    pub fn restores(&self) -> bool {
        self.saved.restores
    }

    /// The editor will not apply the patches that were on their way.
    fn drop_pending(&mut self) {
        self.saved.pending.clear();
        self.ahead.clone_from(&self.text);
    }

    fn fold(&mut self, entry: Entry) -> Result<(), Misfit> {
        self.saved.version = None;
        match entry {
            Entry::Typed(splice) => {
                self.saved.folded += 1;
                self.saved.since = 0;
                splice.apply(&mut self.saved.base)
            }
            Entry::Patch(patch, n) => {
                self.saved.since += n;
                apply_patch(&patch, &mut self.saved.base)
            }
        }
    }
}

/// `n` characters from `from` on are now `text`, and the whole text has `length` characters: a
/// check that both sides have the same one.
#[derive(Debug, Deserialize)]
pub struct Region {
    pub from: usize,
    pub n: usize,
    pub text: String,
    pub length: usize,
}

/// From the plugin, as `method` and `params`.
#[derive(Debug, Deserialize)]
#[serde(tag = "method", content = "params", rename_all = "camelCase")]
pub enum FromPlugin {
    Hello {
        pid: u32,
        /// The editor brings back the texts of tabs that an ended one of its kind had, these
        /// ones; so it may do with those that it opens now.
        #[serde(default)]
        resuming: Option<Vec<String>>,
    },
    Open {
        tab: String,
        uri: String,
        text: String,
        #[serde(default)]
        resume: Option<Resume>,
        /// `text` was brought back from the tab of this name of an editor that ended.
        #[serde(default)]
        restored: Option<String>,
    },
    /// The text after a change: all of it, or what `region` replaced. `point` is where the
    /// cursor is.
    Change {
        tab: String,
        #[serde(default)]
        text: Option<String>,
        #[serde(default)]
        region: Option<Region>,
        #[serde(default)]
        point: Option<Position>,
    },
    Applied {
        tab: String,
        seen: u64,
    },
    /// A `change` whose bytes are not UTF-8, so its text is unknown. The shell makes it of what it
    /// can read; a plugin that cannot send such bytes (Emacs) says it itself. The first such byte is
    /// on line `line` (from 0) of the text that starts at character `from` of the editor's.
    Unreadable {
        tab: String,
        #[serde(default)]
        from: usize,
        line: usize,
    },
    /// As [`Self::Unreadable`], for an `open` that resumes: the tab goes on from the journal's text,
    /// so that what the buffer lacks of others' text never counts as deleted.
    UnreadableResume {
        tab: String,
        uri: String,
        resume: Resume,
        line: usize,
    },
    /// `text`: what the plugin has, which must be what the client has.
    Save {
        tab: String,
        #[serde(default)]
        text: Option<String>,
    },
    Cursor {
        tab: String,
        ranges: Vec<Range>,
    },
    Close {
        tab: String,
        /// The editor quits without saving: what the daemon does not have is not wanted.
        #[serde(default)]
        discard: bool,
        /// The editor writes the file itself: what has no answer is not to be sent.
        #[serde(default)]
        drop: bool,
    },
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Resume {
    pub turn: u64,
    pub seen: u64,
}

pub enum Event {
    /// `id` of a request; `journal` of the tab of a resuming `open`.
    Plugin {
        id: Option<Value>,
        message: FromPlugin,
        journal: Option<Box<Journal>>,
    },
    /// The plugin's end: stdin closed.
    EditorGone,
    Connected,
    Disconnected,
    Answer {
        id: u64,
        result: Result<Value, String>,
    },
    /// The daemon's `edit`, made after it had `revision` edits of the session.
    Patch {
        uri: String,
        revision: u64,
        delta: EditorTextDelta,
    },
    /// The daemon's `cursor`, passed on.
    Cursor(Value),
    /// After [`Action::RetryLater`].
    Retry,
    /// A file that a disconnected tab had open is gone.
    Gone {
        uri: String,
    },
    /// The tab's journal cannot be written.
    NoJournal {
        tab: String,
        why: String,
    },
    /// After [`Action::Offline`]: no daemon can run here now.
    NoOffline(String),
    /// After [`Action::Offline`]: the store is taken for the moment, as a daemon starts or ends, or
    /// another client saves. The saves go on waiting.
    Busy,
}

#[derive(Debug)]
pub enum Action {
    /// Append to the tab's journal. Comes before whatever depends on it.
    Journal {
        tab: String,
        record: Record,
    },
    /// Replace the tab's journal with this record.
    Rewrite {
        tab: String,
        record: Record,
    },
    Forget {
        tab: String,
    },
    /// The journal of `from` is that of `tab` from now on. Where it cannot be moved, the client
    /// ends.
    Rename {
        from: String,
        tab: String,
    },
    /// `id`: of a request.
    Daemon {
        id: Option<u64>,
        message: ToDaemon,
    },
    Plugin(Value),
    RetryLater,
    /// Run a daemon in this process until [`Action::OfflineDone`], as no other runs: it saves.
    Offline,
    OfflineDone,
    /// Keep a text that cannot be shared any more, as no editor may have it later. Where that
    /// fails, the journal of `tab` stays.
    Trash {
        uri: String,
        text: String,
        tab: String,
    },
    /// The `patch` notification for the plugin, as it is sent.
    Patch(String),
    Exit,
}

enum Request {
    Hello,
    Applied {
        tab: String,
    },
    Open {
        tab: String,
        session: String,
    },
    Edit {
        tab: String,
        session: String,
        n: u64,
    },
    Save {
        plugin_id: Value,
        tab: String,
    },
    /// For a left tab: the answer comes after all that the daemon had to tell it.
    Check {
        tab: String,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Daemon {
    Absent,
    /// Connected, with `Hello` not yet answered.
    Greeting,
    /// It answered, and takes named edits.
    Up,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Link {
    Off,
    /// Waits for the answer to `applied`.
    Asking,
    /// `open` was sent.
    Live {
        /// The daemon's patches that the editor applied since: the revision of its next edit.
        n_applied: u64,
        /// The daemon answered it: what it sent before that answer is of an earlier tab of the
        /// file.
        is_answered: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Editor,
    /// The editor's process is gone.
    Gone,
    /// And so long ago that the daemon may have forgotten the tab's session.
    GoneLongAgo,
}

struct Tab {
    id: String,
    journal: Journal,
    link: Link,
    /// The number of `change`s that the editor reported, which its patches must name. The journal
    /// has it only as of the last change that changed anything; a resuming editor tells it.
    turn: u64,
    /// The line of the first bytes that are not UTF-8, from 1, since a report that could not be
    /// read and until one can. The editor's text is unknown then: no patch goes to it.
    unread: Option<usize>,
    /// Until [`Event::Retry`].
    is_waiting: bool,
    owner: Owner,
    /// Saves asked while no daemon ran, by the plugin's ids.
    saves: Vec<Value>,
    /// Sent by a client of its own, after the editor that typed it ended.
    is_left: bool,
    /// The document's text as the daemon told it to this left tab, if it told anything.
    outside: Option<String>,
    /// The daemon refused an edit; all goes as 1 change. Until an edit is answered.
    is_recovering: bool,
    n_journal_bytes: usize,
    waiting: Option<Box<Waiting>>,
    /// The newest cursor of each other person since the plugin was given a patch that it has not
    /// applied: it could not place them, and they would pile up while it is stopped.
    cursors: BTreeMap<String, Value>,
}

impl Tab {
    fn new(id: String, journal: Journal) -> Self {
        Self {
            id,
            turn: journal.saved.turn,
            unread: None,
            journal,
            link: Link::Off,
            is_waiting: false,
            owner: Owner::Editor,
            is_recovering: false,
            n_journal_bytes: 0,
            saves: vec![],
            is_left: false,
            outside: None,
            waiting: None,
            cursors: BTreeMap::new(),
        }
    }
}

/// The editor, as its `hello` told.
#[derive(Default)]
struct Process {
    pid: u32,
    /// It may bring back the text of a tab after it ended.
    restores: bool,
}

pub struct Client {
    /// Random; no other client makes the same session names.
    name: String,
    n_sessions: u64,
    n_requests: u64,
    /// By their ids, so that those of a daemon that ended are taken up in the order they were made.
    requests: BTreeMap<u64, Request>,
    /// In the order of their opening: of 2 tabs of a file only the first is connected.
    tabs: Vec<Tab>,
    editor: Process,
    daemon: Daemon,
    /// [`Action::Offline`] was asked for and not yet [`Action::OfflineDone`].
    is_offline: bool,
    /// After [`Event::Busy`], until [`Event::Retry`].
    is_busy: bool,
    is_editor_gone: bool,
    actions: Vec<Action>,
}

/// Written as it is, not by way of a [`Value`]: a joined patch has tens of thousands of places, and
/// each would be a tree of maps, about 5 KB.
#[derive(Serialize)]
struct PatchMessage<'a> {
    jsonrpc: &'a str,
    method: &'a str,
    params: PatchParams<'a>,
}

#[derive(Serialize)]
struct PatchParams<'a> {
    tab: &'a str,
    turn: u64,
    delta: &'a EditorTextDelta,
}

fn notification(method: &str, params: &Value) -> Action {
    Action::Plugin(json!({"jsonrpc": "2.0", "method": method, "params": params}))
}

fn response(id: &Value, result: Result<Value, String>) -> Action {
    Action::Plugin(match result {
        Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
        Err(message) => {
            json!({"jsonrpc": "2.0", "id": id, "error": {"code": -1, "message": message}})
        }
    })
}

impl Client {
    #[must_use]
    pub fn new(name: String) -> Self {
        Self {
            name,
            n_sessions: 0,
            n_requests: 0,
            requests: BTreeMap::new(),
            tabs: vec![],
            editor: Process::default(),
            daemon: Daemon::Absent,
            is_offline: false,
            is_busy: false,
            is_editor_gone: false,
            actions: vec![],
        }
    }

    /// A client without a plugin, on a connection of its own, that sends what an editor left
    /// whose process is gone. `is_stale`: so long ago that the daemon may have forgotten the
    /// session.
    #[must_use]
    pub fn for_left(
        name: String,
        id: String,
        mut journal: Journal,
        is_stale: bool,
    ) -> (Self, Vec<Action>) {
        if !journal.saved.restores {
            journal.drop_pending();
        }
        journal.saved.closing = true;
        let mut client = Self::new(name);
        client.is_editor_gone = true;
        let mut tab = Tab::new(id, journal);
        tab.is_left = true;
        tab.owner = if is_stale {
            Owner::GoneLongAgo
        } else {
            Owner::Gone
        };
        client.add(tab);
        let actions = std::mem::take(&mut client.actions);
        (client, actions)
    }

    /// The files whose tabs wait for the daemon and had been shared.
    pub fn disconnected_files(&self) -> impl Iterator<Item = &str> {
        let shared = self.tabs.iter().filter(|t| t.journal.saved.opened);
        shared.map(|t| t.journal.uri())
    }

    /// What was typed and has no answer, by the journals of the tabs.
    /// Whether patches of the daemon wait for the editor.
    #[cfg(test)]
    pub(crate) fn is_composing(&self) -> bool {
        self.tabs.iter().any(|tab| tab.waiting.is_some())
    }

    #[cfg(test)]
    pub(crate) fn typed_of(journal: &Journal) -> String {
        let typed = journal.saved.log.iter().filter_map(|entry| match entry {
            Entry::Typed(splice) => Some(splice.insert.as_str()),
            Entry::Patch(..) => None,
        });
        typed.collect()
    }

    /// Panics where a kept text is not the one that all of its patches lead to.
    #[cfg(test)]
    pub(crate) fn assert_kept_texts(&self) {
        for tab in &self.tabs {
            let Journal { saved, text, ahead } = &tab.journal;
            let mut computed = text.clone();
            for (patch, _) in &saved.pending {
                apply_patch(patch, &mut computed).expect("patches that fit");
            }
            assert_eq!(*ahead, computed, "a stale text ahead of {saved:?}");
        }
    }

    pub fn step(&mut self, event: Event) -> Vec<Action> {
        match event {
            Event::Plugin {
                id,
                message,
                journal,
            } => self.plugin(id, message, journal.map(|journal| *journal)),
            Event::EditorGone => self.editor_gone(),
            Event::Connected => {
                self.daemon = Daemon::Greeting;
                let message = ToDaemon::DaemonWriter { named_edits: true };
                self.request(Request::Hello, message);
            }
            Event::Disconnected => self.disconnected(),
            Event::Answer { id, result } => {
                if let Some(request) = self.requests.remove(&id) {
                    self.answer(request, result);
                }
            }
            Event::Patch {
                uri,
                revision,
                delta,
            } => self.patch(&uri, revision, &delta),
            Event::Cursor(params) => {
                if !self.is_editor_gone {
                    self.cursor(params);
                }
            }
            Event::Retry => {
                self.is_busy = false;
                for tab in &mut self.tabs {
                    tab.is_waiting = false;
                }
            }
            Event::NoJournal { tab, why } => {
                if let Some(i) = self.index(&tab) {
                    self.stop(i, &format!("its journal cannot be written: {why}"));
                }
            }
            Event::NoOffline(why) => {
                self.is_offline = false;
                for tab in &mut self.tabs {
                    for id in std::mem::take(&mut tab.saves) {
                        self.actions.push(response(&id, Err(why.clone())));
                    }
                }
            }
            Event::Busy => {
                self.is_offline = false;
                self.is_busy = true;
                self.actions.push(Action::RetryLater);
            }
            Event::Gone { uri } => {
                if let Some(i) = self.tab_of(&uri)
                    && self.tabs[i].link == Link::Off
                {
                    self.stop(i, "the file was deleted");
                }
            }
        }
        self.drive();
        // `leave` and `drive` may both say so.
        let mut actions = std::mem::take(&mut self.actions);
        let n_exits = actions.iter().filter(|a| matches!(a, Action::Exit)).count();
        if n_exits > 1 {
            actions.retain(|a| !matches!(a, Action::Exit));
            actions.push(Action::Exit);
        }
        actions
    }

    fn request(&mut self, request: Request, message: ToDaemon) {
        self.n_requests += 1;
        self.requests.insert(self.n_requests, request);
        self.actions.push(Action::Daemon {
            id: Some(self.n_requests),
            message,
        });
    }

    fn index(&self, id: &str) -> Option<usize> {
        self.tabs.iter().position(|t| t.id == id)
    }

    /// The tab of the file that is connected to the daemon.
    fn tab_of(&self, uri: &str) -> Option<usize> {
        self.tabs.iter().position(|t| t.journal.uri() == uri)
    }

    /// Journals `record` and takes it over; `false` when it does not fit, and the tab is stopped.
    fn record(&mut self, i: usize, record: Record) -> bool {
        let n_bytes = match &record {
            Record::Typed { splice, .. } => splice.insert.len() + 64,
            Record::Forwarded(patch, _) => patch.iter().map(|s| s.insert.len() + 64).sum(),
            _ => 32,
        };
        let tab = &mut self.tabs[i];
        let was_journaled = tab.journal.saved.is_journaled();
        if tab.journal.apply(&record).is_err() {
            self.stop(i, "what the editor and the client know do not fit");
            return false;
        }
        // Until the daemon accepts the file, nothing of it is kept: it may be one it ignores.
        if !tab.journal.saved.is_journaled() {
            return true;
        }
        if !was_journaled {
            let record = Record::All(Box::new(tab.journal.saved.clone()));
            self.actions.push(Action::Rewrite {
                tab: tab.id.clone(),
                record,
            });
            return true;
        }
        tab.n_journal_bytes += n_bytes;
        let n_kept = 4 * tab.journal.text.len() + 2 * 21 * tab.journal.saved.past.len();
        if tab.n_journal_bytes > REWRITE_AFTER_BYTES + n_kept {
            tab.n_journal_bytes = 0;
            let record = Record::All(Box::new(tab.journal.saved.clone()));
            self.actions.push(Action::Rewrite {
                tab: tab.id.clone(),
                record,
            });
        } else {
            self.actions.push(Action::Journal {
                tab: tab.id.clone(),
                record,
            });
        }
        true
    }

    fn add(&mut self, tab: Tab) {
        if tab.journal.saved.is_journaled() {
            self.actions.push(Action::Rewrite {
                tab: tab.id.clone(),
                record: Record::All(Box::new(tab.journal.saved.clone())),
            });
        }
        self.tabs.push(tab);
    }

    fn plugin(&mut self, id: Option<Value>, message: FromPlugin, journal: Option<Journal>) {
        match message {
            FromPlugin::Hello { pid, resuming } => {
                self.editor.pid = pid;
                self.editor.restores = resuming.is_some();
                if let Some(id) = id {
                    self.actions
                        .push(response(&id, Ok(json!({"pid": std::process::id()}))));
                }
                // A daemon that has yet to answer `Hello` is not an absent one: its answer tells.
                if self.daemon != Daemon::Greeting {
                    let up = self.daemon == Daemon::Up;
                    self.actions
                        .push(notification("connected", &json!({"up": up})));
                }
            }
            FromPlugin::Open {
                tab,
                uri,
                text,
                resume,
                restored: None,
            } => self.open(&tab, uri, text, resume, journal),
            FromPlugin::Open {
                tab,
                uri,
                text,
                restored: Some(old),
                ..
            } => self.open_restored(&tab, uri, text, &old, journal),
            FromPlugin::Change {
                tab,
                text,
                region,
                point,
            } => {
                if let Some(i) = self.index(&tab) {
                    self.tabs[i].turn += 1;
                    let turn = self.tabs[i].turn;
                    // A region is of a text that a report which could not be read left unknown.
                    let was_unread = self.tabs[i].unread.is_some();
                    match (text, region) {
                        (Some(text), _) => {
                            self.tabs[i].unread = None;
                            self.change(i, &text, point, turn);
                        }
                        (None, Some(region))
                            if !was_unread && self.change_region(i, &region, turn) => {}
                        _ => (self.actions).push(notification("resend", &json!({"tab": tab}))),
                    }
                }
            }
            FromPlugin::Unreadable { tab, from, line } => {
                if let Some(i) = self.index(&tab) {
                    // A report that cannot be read counts as not made, except that it ends a turn.
                    self.tabs[i].turn += 1;
                    let before = self.tabs[i].journal.text.chars().take(from);
                    let line = before.filter(|c| *c == '\n').count() + line + 1;
                    self.unreadable(i, line);
                }
            }
            FromPlugin::UnreadableResume {
                tab,
                uri,
                resume,
                line,
            } => {
                // Without a journal there is no text to go on from, and `open` refuses.
                let text = journal.as_ref().map(|journal| journal.text.clone());
                let resume = text.is_some().then_some(resume);
                let resume = resume.unwrap_or(Resume { turn: 1, seen: 0 });
                self.open(&tab, uri, text.unwrap_or_default(), Some(resume), journal);
                if let Some(i) = self.index(&tab) {
                    self.unreadable(i, line + 1);
                }
            }
            FromPlugin::Applied { tab, seen } => {
                if let Some(i) = self.index(&tab) {
                    self.applied(i, seen);
                }
            }
            FromPlugin::Save { tab, text } => {
                self.save(id.unwrap_or(Value::Null), &tab, text.as_deref());
            }
            FromPlugin::Cursor { tab, ranges } => {
                if let Some(i) = self.index(&tab)
                    && matches!(self.tabs[i].link, Link::Live { .. })
                {
                    let uri = self.tabs[i].journal.saved.uri.clone();
                    self.actions.push(Action::Daemon {
                        id: None,
                        message: ToDaemon::Cursor { uri, ranges },
                    });
                }
            }
            FromPlugin::Close { tab, discard, drop } => {
                if let Some(i) = self.index(&tab) {
                    // A tab that was never accepted has nothing to send later. Nor has one whose
                    // editor writes the file itself (`drop`), lest the daemon get it twice.
                    if drop
                        || discard && self.daemon != Daemon::Up
                        || !self.tabs[i].journal.saved.opened
                    {
                        self.remove(i);
                    } else {
                        self.tabs[i].journal.saved.restores = false;
                        self.record(i, Record::Closing);
                    }
                }
            }
        }
    }

    fn open(
        &mut self,
        id: &str,
        uri: String,
        text: String,
        resume: Option<Resume>,
        journal: Option<Journal>,
    ) {
        let pid = self.editor.pid;
        match (resume, journal) {
            (Some(resume), Some(mut journal)) if journal.saved.uri == uri => {
                let saved = &mut journal.saved;
                let n_pending = saved.pending.len() as u64;
                let fits = saved.turn <= resume.turn
                    && saved.seen <= resume.seen
                    && resume.seen - saved.seen <= n_pending
                    && !saved.closing;
                saved.pid = pid;
                if !fits || journal.apply(&Record::Applied(resume.seen)).is_err() {
                    return self.refuse_resume(id, "the client's record is older than the buffer");
                }
                // The rest of them the plugin dropped, or never got.
                journal.drop_pending();
                let is_shared = journal.saved.opened;
                let turn = journal.saved.turn;
                self.add(Tab::new(id.to_string(), journal));
                let i = self.tabs.len() - 1;
                self.tabs[i].turn = resume.turn;
                if turn < resume.turn || self.tabs[i].journal.text != text {
                    self.change(i, &text, None, resume.turn);
                }
                if is_shared {
                    self.actions
                        .push(notification("opened", &json!({"tab": id})));
                }
            }
            // Nothing was reported or applied, so the buffer holds nothing to lose.
            (None, _) | (Some(Resume { turn: 0, seen: 0 }), None) => {
                let saved = Saved {
                    uri,
                    pid,
                    base: text.clone(),
                    restores: self.editor.restores,
                    ..Saved::default()
                };
                let ahead = text.clone();
                self.add(Tab::new(id.to_string(), Journal { saved, text, ahead }));
            }
            (Some(_), _) => self.refuse_resume(
                id,
                "what the client kept of this buffer is gone or cannot be read",
            ),
        }
    }

    /// A tab whose text the editor brought back from `old`: it starts from that text, and gets the
    /// shared one from the daemon as changes. Nothing of it goes to the daemon as typed, so nothing
    /// is doubled, and nothing that others deleted comes back. A text that may hold typing that
    /// was never reported, which cannot be told from others' text, is kept as a copy.
    fn open_restored(
        &mut self,
        id: &str,
        uri: String,
        text: String,
        old: &str,
        journal: Option<Journal>,
    ) {
        let journal = journal.filter(|journal| journal.saved.uri == uri);
        let journal = match journal {
            // The text is as recorded: the tab goes on under its new name, as after the client's
            // death. So what the daemon lacks of it stays in 1 journal, however often this happens.
            Some(journal) if journal.text == text => return self.go_on(id, old, journal),
            journal => journal,
        };
        if !(journal.as_ref()).is_some_and(|journal| journal.holds_all_of(&text)) {
            let (uri, text) = (uri.clone(), text.clone());
            let tab = id.into();
            self.actions.push(Action::Trash { uri, text, tab });
        }
        if let Some(mut journal) = journal {
            // What the document may lack of it goes first: the new tab waits behind it.
            journal.saved.restores = false;
            journal.saved.past.clear();
            journal.saved.closing = true;
            journal.saved.pid = self.editor.pid;
            journal.drop_pending();
            if journal.is_all_sent() {
                self.actions.push(Action::Forget { tab: old.into() });
            } else {
                let mut tab = Tab::new(old.to_string(), journal);
                tab.owner = Owner::Gone;
                self.add(tab);
            }
        }
        let saved = Saved {
            uri,
            pid: self.editor.pid,
            base: text.clone(),
            restores: self.editor.restores,
            ..Saved::default()
        };
        let ahead = text.clone();
        self.add(Tab::new(id.to_string(), Journal { saved, text, ahead }));
    }

    fn go_on(&mut self, id: &str, old: &str, mut journal: Journal) {
        // Those that the editor had not applied come again.
        journal.drop_pending();
        journal.saved.pid = self.editor.pid;
        journal.saved.restores = self.editor.restores;
        (journal.saved.turn, journal.saved.seen) = (0, 0);
        journal.saved.closing = false;
        let is_opened = journal.saved.opened;
        // The journal moves: 2 of them would each be sent, if this client were killed in between.
        let (from, tab) = (old.into(), id.into());
        self.actions.push(Action::Rename { from, tab });
        self.add(Tab::new(id.to_string(), journal));
        if is_opened {
            let params = json!({"tab": id});
            self.actions.push(notification("opened", &params));
        }
    }

    /// A plugin tries on `connected` to share anew what is not shared. A restarted client may have
    /// said it before it refuses the `open` that resumes, so it says it again after the refusal.
    fn refuse_resume(&mut self, tab: &str, why: &str) {
        self.refuse(tab, why);
        if self.daemon == Daemon::Up {
            self.actions
                .push(notification("connected", &json!({"up": true})));
        }
    }

    fn refuse(&mut self, tab: &str, why: &str) {
        self.actions
            .push(notification("stopped", &json!({"tab": tab, "why": why})));
    }

    fn change(&mut self, i: usize, text: &str, point: Option<Position>, turn: u64) {
        let point = point.and_then(|point| point.try_to_offset(text).ok());
        let splices = Splice::all_between(&self.tabs[i].journal.text, text, point);
        self.typed(i, splices, turn);
    }

    /// As [`Self::change`], for a report of what changed only: the work does not grow with the
    /// file, as far as that can be. `false`: the two sides do not have the same text.
    fn change_region(&mut self, i: usize, region: &Region, turn: u64) -> bool {
        let text = &self.tabs[i].journal.text;
        let span = byte_at(text, region.from).and_then(|from| {
            let len = byte_at(&text[from..], region.n)?;
            Some(&text[from..from + len])
        });
        let Some(old) = span else {
            return false;
        };
        let length = text.chars().count() - region.n + region.text.chars().count();
        if length != region.length {
            return false;
        }
        let mut splices = Splice::all_between(old, &region.text, None);
        for splice in &mut splices {
            splice.from += region.from;
        }
        self.typed(i, splices, turn);
        true
    }

    /// Says it once, until the text is read again. `line`: the first that cannot be, from 1.
    fn unreadable(&mut self, i: usize, line: usize) {
        if self.tabs[i].unread.replace(line).is_none() {
            let params = json!({"tab": self.tabs[i].id, "line": line});
            self.actions.push(notification("unreadable", &params));
        }
    }

    fn typed(&mut self, i: usize, splices: Vec<Splice>, turn: u64) {
        for splice in splices {
            let Ok(delta) = splice.to_editor_delta(&self.tabs[i].journal.text) else {
                return self.stop(i, "a change does not fit the text");
            };
            if !self.record(i, Record::Typed { splice, turn }) {
                return;
            }
            let tab = &self.tabs[i];
            if let Link::Live { n_applied, .. } = tab.link {
                self.send_edit(i, n_applied, delta, tab.journal.last_n());
            }
        }
        // The change crossed the patches that they were held behind.
        self.pass_cursors(i);
    }

    fn send_edit(&mut self, i: usize, revision: u64, delta: EditorTextDelta, n: u64) {
        let tab = &self.tabs[i];
        let Some(session) = tab.journal.saved.session.clone() else {
            return;
        };
        let message = ToDaemon::Edit {
            uri: tab.journal.saved.uri.clone(),
            revision: usize::try_from(revision).expect("fewer patches than addresses"),
            delta,
            session: Some(session.clone()),
            n: Some(n),
        };
        let tab = tab.id.clone();
        self.request(Request::Edit { tab, session, n }, message);
    }

    fn save(&mut self, plugin_id: Value, tab: &str, text: Option<&str>) {
        let found = self
            .index(tab)
            .filter(|i| self.tabs[*i].journal.saved.opened);
        match found {
            // Whatever the cause: a report of the whole text puts it right.
            Some(i) if text.is_some_and(|text| text != self.tabs[i].journal.text) => {
                self.actions
                    .push(response(&plugin_id, Err(TEXTS_DIFFER.into())));
            }
            Some(i) if matches!(self.tabs[i].link, Link::Live { .. }) => {
                self.ask_save(i, plugin_id);
            }
            Some(i) => self.tabs[i].saves.push(plugin_id),
            None => self.actions.push(response(
                &plugin_id,
                Err("the TeamTypeV daemon does not share this file".into()),
            )),
        }
    }

    fn ask_save(&mut self, i: usize, plugin_id: Value) {
        let tab = &self.tabs[i];
        let uri = tab.journal.saved.uri.clone();
        let tab = tab.id.clone();
        self.request(Request::Save { plugin_id, tab }, ToDaemon::Save { uri });
    }

    fn patch(&mut self, uri: &str, revision: u64, delta: &EditorTextDelta) {
        let Some(i) = self.tab_of(uri) else {
            return;
        };
        let tab = &self.tabs[i];
        if tab.is_left {
            let tab = &mut self.tabs[i];
            let text = tab
                .outside
                .get_or_insert_with(|| tab.journal.saved.base.clone());
            if let Ok(patch) = to_patch(delta, text) {
                let _ = apply_patch(&patch, text);
            }
            return;
        }
        // Else the plugin has, or had, a change that the daemon had not seen: it sends it again.
        if tab.owner != Owner::Editor
            || tab.journal.saved.closing
            || !matches!(
                tab.link,
                Link::Live {
                    is_answered: true,
                    ..
                }
            )
            || revision != tab.journal.last_n()
        {
            return;
        }
        let (session, turn) = (tab.journal.saved.session.clone(), tab.journal.saved.turn);
        let waiting = self.tabs[i].waiting.take();
        let waiting = waiting.filter(|w| w.session == session && w.turn == turn);
        let tab = &self.tabs[i];
        let text = waiting.as_ref().map_or(&tab.journal.ahead, |w| &w.text);
        let Ok(patch) = to_patch(delta, text) else {
            return self.reopen(i);
        };
        if tab.journal.saved.pending.is_empty() {
            return self.forward(i, patch, 1, delta);
        }
        let mut waiting = waiting.unwrap_or_else(|| {
            Box::new(Waiting {
                session,
                turn,
                composed: vec![],
                text: tab.journal.ahead.clone(),
            })
        });
        if waiting.push(&patch).is_err() {
            return self.reopen(i);
        }
        self.tabs[i].waiting = Some(waiting);
    }

    /// `delta` is `patch` as the plugin takes it, made of `n` of the daemon's patches.
    fn forward(&mut self, i: usize, patch: Patch, n: u64, delta: &EditorTextDelta) {
        let (turn, is_unread) = (self.tabs[i].turn, self.tabs[i].unread.is_some());
        let id = self.tabs[i].id.clone();
        if self.record(i, Record::Forwarded(patch, n)) && !is_unread {
            let message = PatchMessage {
                jsonrpc: "2.0",
                method: "patch",
                params: PatchParams {
                    tab: &id,
                    turn,
                    delta,
                },
            };
            let message = serde_json::to_string(&message).expect("strings and numbers");
            self.actions.push(Action::Patch(message));
        }
    }

    /// The plugin has applied all its patches up to `seen`: it gets what waits.
    fn applied(&mut self, i: usize, seen: u64) {
        let saved = &self.tabs[i].journal.saved;
        let n_newly = usize::try_from(seen.saturating_sub(saved.seen)).unwrap_or(usize::MAX);
        let newly = saved.pending.iter().take(n_newly);
        let n_of_daemon: u64 = newly.map(|(_, n)| n).sum();
        if !self.record(i, Record::Applied(seen)) {
            return;
        }
        let tab = &mut self.tabs[i];
        if let Link::Live { n_applied, .. } = &mut tab.link {
            *n_applied += n_of_daemon;
        }
        let saved = &tab.journal.saved;
        if !saved.pending.is_empty() {
            return;
        }
        let is_wanted = !saved.closing && matches!(tab.link, Link::Live { .. });
        let waiting = tab
            .waiting
            .take()
            .filter(|w| is_wanted && w.session == saved.session && w.turn == saved.turn);
        if let Some(waiting) = waiting {
            let Ok((patch, n)) = waiting.join() else {
                return self.reopen(i);
            };
            let Ok(delta) = to_delta(&patch, &self.tabs[i].journal.ahead) else {
                return self.reopen(i);
            };
            self.forward(i, patch, n, &delta);
        }
        self.pass_cursors(i);
    }

    fn pass_cursors(&mut self, i: usize) {
        if let Some(tab) = self.tabs.get_mut(i) {
            let cursors = std::mem::take(&mut tab.cursors);
            let cursors = cursors
                .values()
                .map(|params| notification("cursor", params));
            self.actions.extend(cursors);
        }
    }

    /// A cursor in a tab with a patch on its way is held until the plugin has the text it is in.
    fn cursor(&mut self, params: Value) {
        let person = params["userid"].to_string();
        // The one held before is where this person was, in this file or another.
        for tab in &mut self.tabs {
            tab.cursors.remove(&person);
        }
        let uri = params["uri"].as_str();
        if let Some(i) = uri.and_then(|uri| self.tab_of(uri))
            && !self.tabs[i].journal.saved.pending.is_empty()
        {
            self.tabs[i].cursors.insert(person, params);
        } else {
            self.actions.push(notification("cursor", &params));
        }
    }

    /// The daemon's view of the tab is not to be trusted: it starts anew, with all that the document
    /// lacks as 1 change.
    fn reopen(&mut self, i: usize) {
        if self.tabs[i].is_recovering {
            return self.stop(i, "the daemon keeps refusing changes");
        }
        self.tabs[i].is_recovering = true;
        self.tabs[i].link = Link::Off;
    }

    fn answer(&mut self, request: Request, result: Result<Value, String>) {
        match request {
            Request::Hello => {
                // One that is too old stays as good as absent.
                self.daemon = Daemon::Absent;
                let names = result.is_ok_and(|answer| answer["namedEdits"] == 1);
                if names {
                    self.daemon = Daemon::Up;
                    self.actions
                        .push(notification("connected", &json!({"up": true})));
                } else {
                    // The tabs stay for the daemon that replaces it.
                    let params = json!({"up": false, "why": TOO_OLD});
                    self.actions.push(notification("connected", &params));
                }
            }
            Request::Applied { tab } => {
                let Some(i) = self
                    .index(&tab)
                    .filter(|i| self.tabs[*i].link == Link::Asking)
                else {
                    return;
                };
                self.tabs[i].link = Link::Off;
                let Ok(answer) = result else {
                    return self.stop(i, "the daemon cannot tell what it got");
                };
                let tab = &self.tabs[i];
                let folded = tab.journal.saved.folded;
                let n = answer["n"].as_u64();
                if n.is_none() && tab.owner == Owner::GoneLongAgo && tab.journal.n_typed() > 0 {
                    return self.stop(i, "too old to tell what the daemon got");
                }
                let n = n.unwrap_or(folded).max(folded);
                if !self.record(i, Record::Folded(n)) {
                    return;
                }
                if let Some(version) = version_of_base(&answer, &self.tabs[i].journal.saved)
                    && !self.record(i, Record::Based(version))
                {
                    return;
                }
                if self.tabs[i].is_recovering && !self.record(i, Record::Collapse) {
                    return;
                }
                self.send_open(i);
            }
            Request::Open { tab, session } => {
                let Some(i) = self.current(&tab, &session) else {
                    return;
                };
                match result {
                    Ok(_) => {
                        if let Link::Live { is_answered, .. } = &mut self.tabs[i].link {
                            *is_answered = true;
                        }
                        if !self.tabs[i].journal.saved.opened
                            && self.record(i, Record::Opened)
                            && self.tabs[i].owner == Owner::Editor
                        {
                            let params = json!({"tab": tab});
                            self.actions.push(notification("opened", &params));
                        }
                    }
                    Err(why) if why.contains("Git is running") => {
                        self.tabs[i].link = Link::Off;
                        self.tabs[i].is_waiting = true;
                        self.actions.push(Action::RetryLater);
                    }
                    Err(why) => self.stop(i, &why),
                }
            }
            Request::Edit { tab, session, n } => {
                let Some(i) = self.current(&tab, &session) else {
                    return;
                };
                if result.is_err() {
                    return self.reopen(i);
                }
                self.tabs[i].is_recovering = false;
                if n > self.tabs[i].journal.saved.folded {
                    self.record(i, Record::Folded(n));
                }
            }
            Request::Save { plugin_id, .. } => {
                self.actions.push(response(&plugin_id, result));
                let is_saving = |r: &Request| matches!(r, Request::Save { .. });
                let is_waiting = self.tabs.iter().any(|t| !t.saves.is_empty());
                if self.is_offline && !is_waiting && !self.requests.values().any(is_saving) {
                    self.is_offline = false;
                    self.actions.push(Action::OfflineDone);
                    // It is stopping: what is sent to it now may or may not arrive.
                    self.disconnected();
                }
            }
            Request::Check { tab } => self.send_left(&tab),
        }
    }

    /// The tab, if what was sent in `session` still counts.
    fn current(&self, tab: &str, session: &str) -> Option<usize> {
        let i = self.index(tab)?;
        let tab = &self.tabs[i];
        let is_live = matches!(tab.link, Link::Live { .. });
        (is_live && tab.journal.saved.session.as_deref() == Some(session)).then_some(i)
    }

    /// `open` under a new session, and after it at once what the document lacks: a patch made
    /// before it got these is then crossed, as any patch that a change crosses.
    fn send_open(&mut self, i: usize) {
        self.n_sessions += 1;
        let saved = &self.tabs[i].journal.saved;
        let version = saved.version.clone();
        let session = format!("{}-{}", self.name, self.n_sessions);
        if !self.record(i, Record::Session(session.clone())) {
            return;
        }
        let tab = &mut self.tabs[i];
        tab.link = Link::Live {
            n_applied: 0,
            is_answered: false,
        };
        let saved = &tab.journal.saved;
        let message = ToDaemon::Open {
            uri: saved.uri.clone(),
            content: saved.base.clone(),
            saves_file: false,
            daemon_writes: true,
            session: Some(session.clone()),
            version,
        };
        let mut text = saved.base.clone();
        let mut edits = vec![];
        for entry in &saved.log {
            // No patch can be here: the daemon sends only what it saved, so one that the editor
            // applied after a change means that the document has that change.
            let Entry::Typed(splice) = entry else {
                return self.stop(i, "the daemon lost a change that it had sent on");
            };
            let delta = splice.to_editor_delta(&text);
            let Ok(delta) = delta.and_then(|delta| splice.apply(&mut text).map(|()| delta)) else {
                return self.stop(i, "a change does not fit the text");
            };
            edits.push(delta);
        }
        let is_left = tab.is_left;
        let uri = saved.uri.clone();
        let tab = tab.id.clone();
        self.request(
            Request::Open {
                tab: tab.clone(),
                session,
            },
            message,
        );
        if is_left {
            // First what others changed: the answer comes after it.
            self.request(Request::Check { tab }, ToDaemon::Save { uri });
            return;
        }
        for (n, delta) in (1..).zip(edits) {
            self.send_edit(i, 0, delta, n);
        }
        for plugin_id in std::mem::take(&mut self.tabs[i].saves) {
            self.ask_save(i, plugin_id);
        }
    }

    /// Sends what an editor left only if the file and the document are still what it was typed
    /// into: else it keeps the text as a copy.
    fn send_left(&mut self, id: &str) {
        let Some(i) = self.index(id) else {
            return;
        };
        let tab = &self.tabs[i];
        let journal = &tab.journal;
        if (tab.outside.as_ref()).is_some_and(|text| *text != journal.saved.base) {
            if tab.outside.as_ref() != Some(&journal.text) {
                let uri = journal.saved.uri.clone();
                let text = journal.text.clone();
                let tab = id.into();
                self.actions.push(Action::Trash { uri, text, tab });
            }
            self.tabs[i].journal.saved.restores = false;
            return self.remove(i);
        }
        let mut text = journal.saved.base.clone();
        let mut edits = vec![];
        for entry in &journal.saved.log {
            let Entry::Typed(splice) = entry else {
                return self.stop(i, "the daemon lost a change that it had sent on");
            };
            let delta = splice.to_editor_delta(&text);
            let Ok(delta) = delta.and_then(|delta| splice.apply(&mut text).map(|()| delta)) else {
                return self.stop(i, "a change does not fit the text");
            };
            edits.push(delta);
        }
        for (n, delta) in (1..).zip(edits) {
            self.send_edit(i, 0, delta, n);
        }
    }

    fn disconnected(&mut self) {
        self.daemon = Daemon::Absent;
        for tab in &mut self.tabs {
            tab.link = Link::Off;
            tab.is_waiting = false;
        }
        // Saved by the next daemon, or without one: the editor only waits.
        for request in std::mem::take(&mut self.requests).into_values() {
            if let Request::Save { plugin_id, tab } = request
                && let Some(i) = self.index(&tab)
            {
                self.tabs[i].saves.push(plugin_id);
            }
        }
        if self.is_editor_gone {
            self.leave();
        } else {
            self.actions
                .push(notification("connected", &json!({"up": false})));
        }
    }

    /// Without an editor or a daemon there is nothing to do: the journals stay for a later client.
    fn leave(&mut self) {
        self.tabs.clear();
        self.actions.push(Action::Exit);
    }

    fn editor_gone(&mut self) {
        self.is_editor_gone = true;
        for tab in &mut self.tabs {
            tab.owner = Owner::Gone;
            // Not journaled: a plugin that only restarted this client may still resume.
            tab.journal.saved.closing = true;
            if !tab.journal.saved.restores {
                tab.journal.drop_pending();
            }
        }
        if self.daemon != Daemon::Up {
            // What needs no daemon goes first.
            self.drive();
            self.leave();
        }
    }

    /// Ends the tab and keeps its text where the user finds it: in the buffer, else in the trash,
    /// and in both where the daemon lacks some of what was typed into a file that it had accepted:
    /// the journal goes, and a buffer is not a copy that is written.
    fn stop(&mut self, i: usize, why: &str) {
        let tab = &self.tabs[i];
        if tab.owner == Owner::Editor {
            let params = json!({"tab": tab.id, "why": why});
            self.actions.push(notification("stopped", &params));
        }
        let is_unsent = tab.journal.saved.opened && tab.journal.n_typed() > 0;
        if tab.owner != Owner::Editor || is_unsent {
            self.actions.push(Action::Trash {
                uri: tab.journal.saved.uri.clone(),
                text: tab.journal.text.clone(),
                tab: tab.id.clone(),
            });
        }
        self.tabs[i].journal.saved.restores = false;
        self.remove(i);
    }

    /// Closes the file at the daemon, forgets the journal and the tab.
    fn remove(&mut self, i: usize) {
        let tab = self.tabs.remove(i);
        if matches!(tab.link, Link::Live { .. }) {
            self.actions.push(Action::Daemon {
                id: None,
                message: ToDaemon::Close {
                    uri: tab.journal.saved.uri,
                },
            });
        }
        // Unless the user closed it, the editor may yet bring the text back.
        let is_kept = tab.journal.saved.restores && tab.owner != Owner::Editor;
        if !is_kept {
            self.actions.push(Action::Forget { tab: tab.id });
        }
    }

    /// Does what has become possible.
    fn drive(&mut self) {
        let mut i = 0;
        while i < self.tabs.len() {
            let tab = &self.tabs[i];
            let saved = &tab.journal.saved;
            // An `open` under way may still be refused.
            let is_opening = matches!(tab.link, Link::Live { .. }) && !saved.opened;
            if saved.closing && tab.journal.n_typed() == 0 && !is_opening {
                self.remove(i);
                continue;
            }
            if self.daemon == Daemon::Up
                && tab.link == Link::Off
                && !tab.is_waiting
                && self.tab_of(tab.journal.uri()) == Some(i)
                && saved.pending.is_empty()
            {
                if let Some(session) = saved.session.clone() {
                    let id = tab.id.clone();
                    let uri = saved.uri.clone();
                    self.tabs[i].link = Link::Asking;
                    self.request(
                        Request::Applied { tab: id },
                        ToDaemon::Applied {
                            uri,
                            session,
                            version: true,
                        },
                    );
                } else {
                    let n_tabs = self.tabs.len();
                    self.send_open(i);
                    if self.tabs.len() < n_tabs {
                        continue;
                    }
                }
            }
            i += 1;
        }
        // A daemon that has yet to answer `Hello` holds the store's lock: none can run here.
        let is_waiting = self.tabs.iter().any(|t| !t.saves.is_empty());
        if is_waiting && self.daemon == Daemon::Absent && !self.is_offline && !self.is_busy {
            self.is_offline = true;
            self.actions.push(Action::Offline);
        }
        if self.is_editor_gone && self.tabs.is_empty() {
            self.actions.push(Action::Exit);
        }
    }
}
