// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! A seeded simulation: real core, real OT and named-edit code of the daemon, a model editor
//! that types, deletes, undoes and retypes, 2 editors and 1 peer; deaths of each part at every
//! point, messages delayed, never reordered.
//!
//! Real: the client's core and journal records, `EditorConnection` with its OT, `NamedEdits`,
//! the document and its sync with the peer. Modelled: the plugin, the pipes and sockets, and what
//! `daemon.rs` does around those parts, saving at once. A client dies also between 2 actions of
//! one step.
//!
//! The judge, after all has come to rest
//! - editors, the daemon's document and the peer have the same text
//! - each character, typed once, is there exactly once unless somebody deleted it, and none that
//!   was deleted is there; what only an editor that ended held may be either
//! - what is left of a word is in 1 piece: all type a new word only between words, so only the
//!   session could tear it
//! - nobody's buffer was given up
//!
//! Doubled, returned and torn words are counted against a bound; all else must never happen.
//!
//! `SIM_SEEDS=from..to` runs other seeds; a failure names its seed.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fs;
use std::ops::Range;
use std::path::PathBuf;

use automerge::sync::State as SyncState;
use automerge::transaction::Transactable;
use automerge::{ActorId, AutoCommit, Change, ObjType, ReadDoc};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use serde_json::{Value, json};

use crate::config::AppConfig;
use crate::document::{Content, Document};
use crate::editor_connection::EditorConnection;
use crate::editor_protocol::{
    EditorProtocolMessageFromEditor as ToDaemon, EditorProtocolMessageToEditor as ToEditor,
};
use crate::editor_session::{Action, Client, Event, FromPlugin, Journal, Record, Region, Resume};
use crate::named_edits::NamedEdits;
use crate::path::RelativePath;
use crate::store::Applied;
use crate::types::{ComponentMessage, PatchEffect, Position, TextDelta};

const FILE: &str = "f";
/// No editor's pid.
const PEER: u32 = 0;
const N_EDITORS: usize = 2;
/// Processes that send what ended editors left, after the editors' own.
const N_LEFT: usize = 2;
const N_STEPS: usize = 500;
/// Of the 100 seeds of the silent editor, at most so many may end with a word torn. As many did
/// when every patch reached the client on its own: 16 of 1000 seeds, against 15 with patches joined.
const MAX_TORN_AFTER_SILENCE: usize = 3;

/// Of the 300 default seeds, those that are known to end with a word torn that Automerge alone
/// keeps whole: the editor protocol places by position, with nothing to anchor to
/// (`docs/editor-session.md`). Any other seed that breaks a rule fails the test.
/// Seeds beyond the 300 that found a broken rule of the core or the plugin: `resume.seen` ignored,
/// no empty edit for a dropped patch, a patch applied over an unreported change.
const ALSO: [u64; 3] = [3655, 676, 5280];
/// As above, of the 300 seeds with editors that restore.
const TORN_RESTORED: [u64; 2] = [67, 237];

/// From the daemon to a client.
enum Down {
    Connected,
    Answer(u64, Result<Value, String>),
    Edit(String, usize, crate::types::EditorTextDelta),
    Disconnected,
}

struct Daemon {
    /// Saved: it survives the daemon.
    doc: Document,
    applied: HashMap<String, Applied>,
    /// What the daemon last wrote, and the version of the document then.
    file: String,
    file_heads: Vec<automerge::ChangeHash>,
    is_up: bool,
    connections: BTreeMap<usize, EditorConnection>,
    named: NamedEdits<RelativePath>,
    /// The client in whose process it runs, only to save.
    offline_for: Option<usize>,
}

#[derive(Default)]
struct Connection {
    /// Which daemon connection; none while there is none.
    id: Option<usize>,
    up: VecDeque<(Option<u64>, ToDaemon)>,
    down: VecDeque<Down>,
}

struct Process {
    /// The client holds its journals locked.
    number: usize,
    client: Client,
    connection: Connection,
}

#[derive(Default)]
struct Editor {
    is_alive: bool,
    /// The editor's text; none before its first open and after it ended.
    buffer: String,
    tab: String,
    turn: u64,
    seen: u64,
    is_unreported: bool,
    /// Its last report could not be read.
    is_unreadable: bool,
    /// The text of an `open` that the client has not kept yet; nothing is reported until then.
    opened_with: Option<String>,
    /// The text as the client has it, if the plugin knows: it can then report only what changed.
    told: Option<String>,
    point: usize,
    /// Characters typed of the word being typed, the last one.
    typing: Option<(usize, char)>,
    /// What it deleted, with the last character typed by somebody before it.
    undo: Vec<(Option<char>, String)>,
    /// Characters whose state the client has not been told.
    untold: Vec<char>,
    /// Characters that a client read, or a pipe held, and that are in no journal yet.
    unjournaled: Vec<char>,
    /// Sent and not yet read by the client, with the characters each one tells of.
    out: VecDeque<(Option<Value>, FromPlugin, Vec<char>)>,
    /// From the client.
    inbox: VecDeque<Value>,
    pid: u32,
    /// What its backup holds, written at any earlier time.
    backup: Option<String>,
    /// The tab that the buffer of this one was brought back from, until `opened`.
    restored: Option<String>,
}

/// Who wants a character gone.
#[derive(Default)]
struct Fate {
    /// The pids of the editors that deleted it, `PEER` for the peer.
    deleted_by: BTreeSet<u32>,
    /// Who deleted it has ended, or undid it while another had deleted it too, or before: whether
    /// that one meant the character that was there then, or the one typed back, is not told.
    is_either: bool,
    /// It was with an editor that ended, and nowhere else known.
    died: bool,
    was_undone: bool,
    /// Editors that typed it back: 2 that did so at once have typed it twice.
    restored_by: BTreeSet<u32>,
}

impl Fate {
    fn delete(&mut self, by: u32) {
        self.deleted_by.insert(by);
        self.is_either |= self.was_undone;
    }
}

/// What a person or program did, in their own view of the text. In it, what ends a word is named
/// by the word (`end_of`), so that each character can be told apart.
struct Act {
    /// The actions whose effects its author had seen.
    seen: BTreeSet<usize>,
    /// The character that `insert` went after; none at the start.
    after: Option<char>,
    insert: String,
    delete: Vec<char>,
}

/// What one author has seen: 1 for each editor, then the peer.
#[derive(Default)]
struct View {
    seen: BTreeSet<usize>,
    chars: BTreeSet<char>,
}

fn is_end(c: char) -> bool {
    matches!(c, ' ' | '\n')
}

struct World {
    forgot: BTreeMap<String, String>,
    /// The editors bring back their unsaved texts after they ended, as VS Code does.
    restores: bool,
    /// What an ended editor's backup holds, and of which tab, by its place.
    backups: BTreeMap<usize, (String, String)>,
    /// Restored texts, and those of them of which a copy was made.
    n_restored: usize,
    n_copied: usize,
    /// How likely an editor ends once a patch is in its text, before it says `applied`.
    ends_in_patch: f64,
    /// How likely a report of an editor cannot be read, as its text is not UTF-8.
    unreadable: f64,
    /// Texts that a client kept as copies, as it could not send them.
    copies: Vec<String>,
    /// What one person typed on at one place, word after word, by the last of its characters.
    sentences: Vec<Vec<char>>,
    /// The editor whose journal each client without one took.
    left_by: BTreeMap<usize, u32>,
    rng: StdRng,
    dir: PathBuf,
    daemon: Daemon,
    peer: Document,
    peer_state: SyncState,
    daemon_state: SyncState,
    to_peer: VecDeque<automerge::sync::Message>,
    from_peer: VecDeque<automerge::sync::Message>,
    editors: Vec<Editor>,
    processes: Vec<Option<Process>>,
    /// Clients of editors that ended, sending what those left.
    journals: BTreeMap<String, Vec<Record>>,
    locks: BTreeMap<String, usize>,
    /// The steps in which editor 0 does nothing, as one that is suspended, while the peer types.
    silent: Range<usize>,
    /// Client 0 ends, and one goes on from its journals, after every step in which patches wait.
    restarts_composing: bool,
    /// For how many steps a daemon that starts or ends still has the store.
    n_locked_steps: usize,
    chars: BTreeMap<char, Fate>,
    words: Vec<Vec<char>>,
    acts: Vec<Act>,
    views: Vec<View>,
    finished: BTreeSet<usize>,
    next_char: u32,
    n_connections: usize,
    n_tabs: usize,
    n_clients: usize,
    n_pids: u32,
    log: Vec<String>,
}

const TRACE: bool = false;

thread_local! {
    /// What this thread's run traces, while a test asks for it.
    static RECORDED: RefCell<Option<Vec<String>>> = const { RefCell::new(None) };
}

macro_rules! trace {
    ($($t:tt)*) => {
        if TRACE {
            eprintln!($($t)*);
        }
        RECORDED.with_borrow_mut(|recorded| {
            if let Some(recorded) = recorded {
                recorded.push(format!($($t)*));
            }
        });
    };
}

fn path() -> RelativePath {
    RelativePath::new(FILE)
}

fn offset(text: &str, position: &Position) -> usize {
    position
        .try_to_offset(text)
        .expect("a position in the text")
}

/// Where a new word may start.
fn boundaries(text: &[char]) -> Vec<usize> {
    let is_one = |at: &usize| *at == 0 || matches!(text[at - 1], ' ' | '\n');
    (0..=text.len()).filter(is_one).collect()
}

impl World {
    fn new(seed: u64, dir: PathBuf) -> Self {
        let mut doc = Document::default();
        // Automerge orders concurrent changes by who made them: the same in every run.
        doc.set_actor_from_hex("aa");
        doc.set_file(Content::String(String::new()), &path());
        let mut world = Self {
            forgot: BTreeMap::new(),
            restores: false,
            backups: BTreeMap::new(),
            n_restored: 0,
            n_copied: 0,
            ends_in_patch: 0.0,
            unreadable: 0.0,
            rng: StdRng::seed_from_u64(seed),
            copies: vec![],
            sentences: vec![],
            left_by: BTreeMap::new(),
            daemon: Daemon {
                doc,
                applied: HashMap::new(),
                file: String::new(),
                file_heads: vec![],
                is_up: true,
                connections: BTreeMap::new(),
                named: NamedEdits::new(),
                offline_for: None,
            },
            peer: Document::default(),
            peer_state: SyncState::new(),
            daemon_state: SyncState::new(),
            to_peer: VecDeque::new(),
            from_peer: VecDeque::new(),
            editors: std::iter::repeat_with(Editor::default)
                .take(N_EDITORS)
                .collect(),
            processes: std::iter::repeat_with(|| None)
                .take(N_EDITORS + N_LEFT)
                .collect(),
            journals: BTreeMap::new(),
            locks: BTreeMap::new(),
            silent: 0..0,
            restarts_composing: false,
            n_locked_steps: 0,
            chars: BTreeMap::new(),
            words: vec![],
            acts: vec![],
            views: std::iter::repeat_with(View::default)
                .take(N_EDITORS + 1)
                .collect(),
            finished: BTreeSet::new(),
            next_char: u32::from('🀀'),
            n_connections: 0,
            n_tabs: 0,
            n_clients: 0,
            n_pids: 0,
            log: vec![],
            dir,
        };
        world.write_file();
        world.peer.set_actor_from_hex("bb");
        world.sync_peer_fully();
        world
    }

    fn file_path(&self) -> PathBuf {
        self.dir.join(FILE)
    }

    fn uri(&self) -> String {
        format!("file://{}", self.file_path().display())
    }

    fn doc_text(&self) -> String {
        match self.daemon.doc.current_file_content(&path()) {
            Some(Content::String(text)) => text.clone(),
            _ => panic!("the file is gone"),
        }
    }

    fn write_file(&mut self) {
        self.daemon.file = self.doc_text();
        fs::write(self.file_path(), &self.daemon.file).expect("write");
        self.daemon.file_heads = self.daemon.doc.get_heads();
    }

    fn sync_peer_fully(&mut self) {
        loop {
            let to_peer = self
                .daemon
                .doc
                .generate_sync_message(&mut self.daemon_state);
            if let Some(message) = &to_peer {
                let _ = self
                    .peer
                    .receive_sync_message_log_patches(message.clone(), &mut self.peer_state);
            }
            let from_peer = self.peer.generate_sync_message(&mut self.peer_state);
            if let Some(message) = &from_peer {
                let _ = self
                    .daemon
                    .doc
                    .receive_sync_message_log_patches(message.clone(), &mut self.daemon_state);
            }
            if to_peer.is_none() && from_peer.is_none() {
                return;
            }
        }
    }

    fn new_word(&mut self) -> (usize, char) {
        let c = self.new_char();
        self.words.push(vec![c]);
        (self.words.len() - 1, c)
    }

    fn new_char(&mut self) -> char {
        let c = char::from_u32(self.next_char).expect("a character");
        self.next_char += 1;
        self.chars.insert(c, Fate::default());
        c
    }

    /// A whole finished word and what ends it, somewhere in `text`.
    fn pick_word(&mut self, text: &[char]) -> Option<(usize, usize)> {
        let ends = |c: &char| matches!(c, ' ' | '\n');
        let starts: Vec<usize> = boundaries(text)
            .into_iter()
            .filter(|at| *at < text.len() && !ends(&text[*at]))
            .filter(|at| {
                let word = self.words.iter().position(|w| w.contains(&text[*at]));
                word.is_some_and(|w| self.finished.contains(&w))
            })
            .collect();
        if starts.is_empty() {
            return None;
        }
        let start = starts[self.rng.random_range(0..starts.len())];
        let end = text[start..].iter().position(ends)?;
        Some((start, start + end + 1))
    }

    // What people did, for the replay in Automerge alone.

    /// Stands for what ends the word of the last character in `text`, as `text[at]` does.
    fn end_of(&self, text: &[char], at: usize) -> char {
        let last = text[..at].iter().rev().find(|c| !is_end(**c));
        let word = last.and_then(|c| self.words.iter().position(|w| w.contains(c)));
        let word = word.map_or(0, |word| word + 1);
        char::from_u32(0xE000 + u32::try_from(word).expect("few")).expect("a character")
    }

    fn named(&self, text: &[char]) -> Vec<char> {
        let name = |(at, c): (usize, &char)| {
            if is_end(*c) {
                self.end_of(text, at)
            } else {
                *c
            }
        };
        text.iter().enumerate().map(name).collect()
    }

    /// What `view` shows now, and what went from it.
    fn observe(&self, view: &mut View, text: &str) {
        let text: Vec<char> = text.chars().collect();
        let chars: BTreeSet<char> = self.named(&text).into_iter().collect();
        for (n, act) in self.acts.iter().enumerate() {
            let shows = act.insert.chars().any(|c| chars.contains(&c));
            let took = (act.delete.iter()).any(|c| view.chars.contains(c) && !chars.contains(c));
            if shows || took {
                view.seen.insert(n);
            }
        }
        view.chars = chars;
    }

    fn observe_all(&mut self) {
        let mut views = std::mem::take(&mut self.views);
        for (i, view) in views.iter_mut().enumerate() {
            match self.editors.get(i) {
                Some(editor) if editor.is_alive => self.observe(view, &editor.buffer),
                Some(_) => *view = View::default(),
                None => {
                    if let Some(Content::String(text)) = self.peer.current_file_content(&path()) {
                        self.observe(view, &text.clone());
                    }
                }
            }
        }
        self.views = views;
    }

    /// Records that the author of `view` made `old` into `old` with `n_deleted` characters at
    /// `at` replaced by `insert`.
    fn act(&mut self, view: &mut View, old: &[char], at: usize, n_deleted: usize, insert: &[char]) {
        let mut new = old.to_vec();
        new.splice(at..at + n_deleted, insert.iter().copied());
        let (old, new) = (self.named(old), self.named(&new));
        let act = Act {
            seen: view.seen.clone(),
            after: at.checked_sub(1).map(|at| old[at]),
            insert: new[at..at + insert.len()].iter().collect(),
            delete: old[at..at + n_deleted].to_vec(),
        };
        view.seen.insert(self.acts.len());
        view.chars = new.into_iter().collect();
        self.acts.push(act);
    }

    fn act_in_editor(&mut self, i: usize, at: usize, n_deleted: usize, insert: &[char]) {
        let old: Vec<char> = self.editors[i].buffer.chars().collect();
        let mut view = std::mem::take(&mut self.views[i]);
        self.act(&mut view, &old, at, n_deleted, insert);
        self.views[i] = view;
    }

    /// The text that Automerge alone makes of the same actions, each made with what its author
    /// had seen. The actions in `late` count as made after much else: of 2 insertions at 1 place
    /// that did not see each other, Automerge puts first the one with the longer history.
    fn replay(&self, late: &BTreeSet<usize>) -> Vec<char> {
        let mut all = AutoCommit::new();
        let text = all
            .put_object(automerge::ROOT, "t", ObjType::Text)
            .expect("a text");
        all.commit();
        let start = all.get_last_local_change().expect("made");
        // Each action's change, and all the actions that came before it.
        let mut made: Vec<(Change, BTreeSet<usize>)> = vec![];
        for (n, act) in self.acts.iter().enumerate() {
            let mut before = act.seen.clone();
            for seen in &act.seen {
                before.extend(&made[*seen].1);
            }
            let mut doc = AutoCommit::new();
            let changes = before.iter().map(|seen| made[*seen].0.clone());
            doc.apply_changes(std::iter::once(start.clone()).chain(changes))
                .expect("made before");
            let actor = u32::try_from(n).expect("few").to_be_bytes();
            doc.set_actor(ActorId::from(actor));
            if late.contains(&n) {
                for i in 0..2000 {
                    doc.put(automerge::ROOT, "pad", i).expect("put");
                }
            }
            let chars = |doc: &AutoCommit| -> Vec<char> {
                doc.text(&text).expect("a text").chars().collect()
            };
            for c in &act.delete {
                if let Some(at) = chars(&doc).iter().position(|d| d == c) {
                    doc.splice_text(&text, at, 1, "").expect("splice");
                }
            }
            let at = act.after.map_or(0, |after| {
                let at = chars(&doc).iter().position(|d| *d == after);
                at.map_or(0, |at| at + 1)
            });
            doc.splice_text(&text, at, 0, &act.insert).expect("splice");
            // An action that changed nothing leaves the change before it.
            doc.put(automerge::ROOT, "n", i64::try_from(n).expect("few"))
                .expect("put");
            let change = doc.get_last_local_change().expect("made");
            all.apply_changes([change.clone()]).expect("applies");
            made.push((change, before));
        }
        all.text(&text).expect("a text").chars().collect()
    }

    /// Whether Automerge alone tears the word too, were the actions that typed it, or those that
    /// typed what now stands within it, the later ones.
    fn is_torn_without_session(&self, word: &[char], text: &[char]) -> bool {
        let inside: Vec<usize> = word
            .iter()
            .filter_map(|c| text.iter().position(|d| d == c))
            .collect();
        let (first, last) = (inside.iter().min(), inside.iter().max());
        let between = &text[*first.expect("there")..=*last.expect("there")];
        let typed = |is_word: bool| -> BTreeSet<usize> {
            let typed_by = |act: &&Act| {
                (act.insert.chars()).any(|c| between.contains(&c) && word.contains(&c) == is_word)
            };
            let acts = self.acts.iter().enumerate();
            acts.filter(|(_, act)| typed_by(act))
                .map(|(n, _)| n)
                .collect()
        };
        [BTreeSet::new(), typed(true), typed(false)]
            .iter()
            .any(|late| is_torn(word, &self.replay(late)))
    }

    // What people do.

    fn type_in_editor(&mut self, i: usize) {
        let mut text: Vec<char> = self.editors[i].buffer.chars().collect();
        let typing = self.editors[i].typing.and_then(|(word, last)| {
            let at = text.iter().position(|c| *c == last)?;
            Some((word, at + 1))
        });
        let c = match typing {
            Some((word, at)) if self.rng.random_bool(0.7) => {
                let c = self.new_char();
                self.words[word].push(c);
                self.act_in_editor(i, at, 0, &[c]);
                text.insert(at, c);
                self.editors[i].typing = Some((word, c));
                self.editors[i].point = at + 1;
                c
            }
            _ => {
                // Half the time, the person goes on behind the word typed last.
                let behind = self.editors[i].typing.take().and_then(|(word, last)| {
                    self.finished.insert(word);
                    let at = text.iter().position(|c| *c == last)? + 2;
                    let is_end = matches!(text.get(at - 1), Some(' ' | '\n'));
                    (is_end && self.rng.random_bool(0.5)).then_some(at)
                });
                let previous = behind.map(|at| text[at - 2]);
                let places = boundaries(&text);
                let at = behind.unwrap_or_else(|| places[self.rng.random_range(0..places.len())]);
                let (word, c) = self.new_word();
                let end = if self.rng.random_bool(0.3) { '\n' } else { ' ' };
                let sentence = previous
                    .and_then(|previous| self.sentences.iter_mut().find(|s| s.contains(&previous)));
                match sentence {
                    Some(sentence) => sentence.push(c),
                    None => self.sentences.push(vec![c]),
                }
                self.act_in_editor(i, at, 0, &[c, end]);
                text.splice(at..at, [c, end]);
                self.editors[i].typing = Some((word, c));
                self.editors[i].point = at + 1;
                c
            }
        };
        if let Some((word, last)) = self.editors[i].typing {
            // The sentence goes by the last character of each word.
            let previous = self.words[word].iter().rev().nth(1).copied();
            if let Some(previous) = previous
                && let Some(end) = (self.sentences.iter_mut())
                    .filter_map(|s| s.last_mut())
                    .find(|end| **end == previous)
            {
                *end = last;
            }
        }
        self.changed(i, &text, vec![c]);
    }

    fn delete_in_editor(&mut self, i: usize) {
        self.report_if_unreported(i);
        let mut text: Vec<char> = self.editors[i].buffer.chars().collect();
        let Some((from, to)) = self.pick_word(&text) else {
            return;
        };
        self.act_in_editor(i, from, to - from, &[]);
        let gone: String = text.drain(from..to).collect();
        let letters: Vec<char> = gone
            .chars()
            .filter(|c| self.chars.contains_key(c))
            .collect();
        for c in &letters {
            self.chars
                .get_mut(c)
                .expect("typed")
                .delete(self.editors[i].pid);
        }
        // Spaces and line ends are not told apart from one another.
        let before = text[..from]
            .iter()
            .rev()
            .find(|c| self.chars.contains_key(c));
        let before = before.copied();
        self.editors[i].undo.push((before, gone));
        self.editors[i].point = from;
        self.changed(i, &text, letters);
        self.report(i);
    }

    /// Types back what was deleted last, as an editor's undo does.
    fn undo_in_editor(&mut self, i: usize) {
        self.report_if_unreported(i);
        let Some((before, gone)) = self.editors[i].undo.pop() else {
            return;
        };
        let mut text: Vec<char> = self.editors[i].buffer.chars().collect();
        // Another one may have brought it back.
        if gone
            .chars()
            .any(|c| self.chars.contains_key(&c) && text.contains(&c))
        {
            return;
        }
        let near = before.and_then(|b| text.iter().position(|c| *c == b));
        let places = boundaries(&text);
        // After what ends its word.
        let at = near.map_or(0, |at| at + 2);
        let at = places.iter().copied().find(|p| *p >= at).unwrap_or(0);
        let letters: Vec<char> = gone
            .chars()
            .filter(|c| self.chars.contains_key(c))
            .collect();
        let pid = self.editors[i].pid;
        for c in &letters {
            let fate = self.chars.get_mut(c).expect("typed");
            fate.deleted_by.remove(&pid);
            fate.is_either |= !fate.deleted_by.is_empty();
            fate.deleted_by.clear();
            fate.was_undone = true;
            fate.restored_by.insert(pid);
        }
        let back: Vec<char> = gone.chars().collect();
        self.act_in_editor(i, at, 0, &back);
        text.splice(at..at, gone.chars());
        self.editors[i].point = at + gone.chars().count();
        self.changed(i, &text, letters);
        self.report(i);
    }

    fn report_if_unreported(&mut self, i: usize) {
        if self.editors[i].is_unreported {
            self.report(i);
        }
    }

    fn changed(&mut self, i: usize, text: &[char], letters: Vec<char>) {
        trace!(
            "editor {i} {:?} -> {:?}",
            self.editors[i].buffer,
            text.iter().collect::<String>()
        );
        let editor = &mut self.editors[i];
        editor.buffer = text.iter().collect();
        editor.is_unreported = true;
        editor.untold.extend(letters);
    }

    /// The peer types a word or deletes one.
    fn type_at_peer(&mut self) {
        let Some(Content::String(text)) = self.peer.current_file_content(&path()) else {
            return;
        };
        let mut text: Vec<char> = text.chars().collect();
        // As a peer's editor tells it: exactly what was typed or deleted.
        let mut delta = TextDelta::default();
        let old = text.clone();
        let mut view = std::mem::take(&mut self.views[N_EDITORS]);
        if self.rng.random_bool(0.75) {
            let places = boundaries(&text);
            let at = places[self.rng.random_range(0..places.len())];
            let (word, c) = self.new_word();
            let d = self.new_char();
            self.words[word].push(d);
            self.finished.insert(word);
            delta.retain(at);
            delta.insert(&String::from_iter([c, d, ' ']));
            self.act(&mut view, &old, at, 0, &[c, d, ' ']);
        } else if let Some((from, to)) = self.pick_word(&text) {
            delta.retain(from);
            delta.delete(to - from);
            self.act(&mut view, &old, from, to - from, &[]);
            for c in text.drain(from..to) {
                if let Some(fate) = self.chars.get_mut(&c) {
                    fate.delete(PEER);
                }
            }
        }
        self.views[N_EDITORS] = view;
        self.peer
            .apply_delta_to_doc(&delta, &path())
            .expect("a change of the peer's text");
        trace!(
            "PEER types {delta:?}; {:?}",
            self.peer.current_file_content(&path())
        );
    }

    // The plugin.

    fn send(&mut self, i: usize, id: Option<Value>, message: FromPlugin, letters: Vec<char>) {
        self.editors[i].out.push_back((id, message, letters));
    }

    fn report(&mut self, i: usize) {
        let editor = &mut self.editors[i];
        if editor.opened_with.is_some() {
            return;
        }
        editor.turn += 1;
        if self.unreadable > 0.0 && self.rng.random_bool(self.unreadable) {
            // Its text is not UTF-8 for now: it reports again once that is mended.
            editor.is_unreadable = true;
            let tab = editor.tab.clone();
            let (from, line) = (0, 0);
            let message = FromPlugin::Unreadable { tab, from, line };
            return self.send(i, None, message, vec![]);
        }
        editor.is_unreported = false;
        let text = editor.buffer.clone();
        let before: String = text.chars().take(editor.point).collect();
        let line = before.matches('\n').count();
        let character = before.chars().rev().take_while(|c| *c != '\n').count();
        let told = editor.told.replace(text.clone());
        let region = told.filter(|_| self.rng.random_bool(0.5)).map(|told| {
            let old: Vec<char> = told.chars().collect();
            let new: Vec<char> = text.chars().collect();
            let from = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
            let ends = old[from..].iter().rev().zip(new[from..].iter().rev());
            let end = ends.take_while(|(a, b)| a == b).count();
            Region {
                from,
                n: old.len() - end - from,
                text: new[from..new.len() - end].iter().collect(),
                length: new.len(),
            }
        });
        let message = FromPlugin::Change {
            tab: editor.tab.clone(),
            text: region.is_none().then_some(text),
            region,
            point: Some(Position { line, character }),
        };
        // A part after a report that could not be read is asked for again, as the whole: until
        // then, what it tells of is in this buffer alone.
        let is_partial = matches!(message, FromPlugin::Change { text: None, .. });
        editor.is_unreadable &= is_partial;
        let letters = if editor.is_unreadable {
            vec![]
        } else {
            std::mem::take(&mut editor.untold)
        };
        self.send(i, None, message, letters);
    }

    fn open_message(&self, i: usize, resume: Option<Resume>) -> FromPlugin {
        if let Some(resume) = resume
            && self.editors[i].is_unreadable
        {
            return FromPlugin::UnreadableResume {
                tab: self.editors[i].tab.clone(),
                uri: self.uri(),
                resume,
                line: 0,
            };
        }
        FromPlugin::Open {
            tab: self.editors[i].tab.clone(),
            uri: self.uri(),
            text: (self.editors[i].opened_with.clone())
                .unwrap_or_else(|| self.editors[i].buffer.clone()),
            resume,
            restored: self.editors[i].restored.clone(),
        }
    }

    /// A new editor opens the file.
    fn start_editor(&mut self, i: usize) {
        self.n_pids += 1;
        self.n_tabs += 1;
        let mut buffer = fs::read_to_string(self.file_path()).expect("file");
        let mut restored = None;
        if let Some((tab, backup)) = self.backups.remove(&i) {
            self.n_restored += 1;
            restored = Some(tab);
            buffer = backup;
            // Back in a buffer: it must not get lost.
            for c in buffer.chars() {
                if let Some(fate) = self.chars.get_mut(&c) {
                    fate.died = false;
                }
            }
        }
        self.editors[i] = Editor {
            restored,
            is_alive: true,
            buffer,
            tab: format!("tab{}", self.n_tabs),
            pid: self.n_pids,
            ..Editor::default()
        };
        self.editors[i].opened_with = Some(self.editors[i].buffer.clone());
        self.start_client(i, None);
    }

    fn start_client(&mut self, i: usize, resume: Option<Resume>) {
        self.n_clients += 1;
        self.processes[i] = Some(Process {
            number: self.n_clients,
            client: Client::new(format!("client{}", self.n_clients)),
            connection: Connection::default(),
        });
        let editor = &mut self.editors[i];
        editor.inbox.clear();
        let unread = editor.out.drain(..).flat_map(|(.., letters)| letters);
        let unread: Vec<char> = unread.collect();
        editor.unjournaled.extend(unread);
        let pid = self.editors[i].pid;
        let resuming = self
            .restores
            .then(|| self.editors[i].restored.iter().cloned().collect());
        let hello = FromPlugin::Hello { pid, resuming };
        self.send(i, Some(json!(0)), hello, vec![]);
        let open = self.open_message(i, resume);
        self.send(i, None, open, vec![]);
    }

    /// The plugin noticed that its client ended.
    fn resume(&mut self, i: usize) {
        trace!(
            "RESUME {i} turn {} seen {} {:?}",
            self.editors[i].turn, self.editors[i].seen, self.editors[i].buffer
        );
        if self.editors[i].opened_with.is_some() {
            return self.start_client(i, None);
        }
        let resume = Resume {
            turn: self.editors[i].turn,
            seen: self.editors[i].seen,
        };
        if self.editors[i].is_unreadable {
            // The client cannot read the text of the `open`: a later report tells it.
            self.editors[i].is_unreported = true;
            self.editors[i].told = None;
        } else {
            // All that the buffer has is in the text of the `open`.
            self.editors[i].is_unreported = false;
            self.editors[i].told = Some(self.editors[i].buffer.clone());
            let untold = std::mem::take(&mut self.editors[i].untold);
            self.editors[i].unjournaled.extend(untold);
        }
        self.start_client(i, Some(resume));
    }

    fn plugin_reads(&mut self, i: usize) {
        let Some(message) = self.editors[i].inbox.pop_front() else {
            return;
        };
        let params = &message["params"];
        match message["method"].as_str() {
            Some("opened") if params["tab"] == self.editors[i].tab.as_str() => {
                let editor = &mut self.editors[i];
                editor.restored = None;
                if let Some(opened) = editor.opened_with.take() {
                    editor.told = Some(opened);
                }
            }
            Some("resend") if params["tab"] == self.editors[i].tab.as_str() => {
                self.editors[i].told = None;
                self.report(i);
            }
            Some("patch") => {
                if params["tab"] != self.editors[i].tab.as_str() {
                    return;
                }
                if self.editors[i].is_unreported {
                    self.report(i);
                } else if params["turn"] == self.editors[i].turn {
                    self.apply(i, &params["delta"]);
                    let buffer = self.editors[i].buffer.clone();
                    self.editors[i].told = self.editors[i].told.as_ref().map(|_| buffer);
                    if self.ends_in_patch > 0.0 && self.rng.random_bool(self.ends_in_patch) {
                        // It reports nothing of the buffer: the text of a patch that is not
                        // answered would count as typed.
                        let close = FromPlugin::Close {
                            tab: self.editors[i].tab.clone(),
                            discard: false,
                            drop: false,
                        };
                        self.send(i, None, close, vec![]);
                        self.kill_editor(i);
                        return;
                    }
                    let editor = &mut self.editors[i];
                    editor.seen += 1;
                    let applied = FromPlugin::Applied {
                        tab: editor.tab.clone(),
                        seen: editor.seen,
                    };
                    self.send(i, None, applied, vec![]);
                }
            }
            Some("stopped") => panic!("editor {i} gave its buffer up: {}", params["why"]),
            _ => {}
        }
    }

    fn apply(&mut self, i: usize, delta: &Value) {
        trace!("editor {i} applies {delta} to {:?}", self.editors[i].buffer);
        let delta: crate::types::EditorTextDelta =
            serde_json::from_value(delta.clone()).expect("a delta");
        let before = &self.editors[i].buffer;
        let mut text: Vec<char> = before.chars().collect();
        for op in delta.0.iter().rev() {
            let from = offset(before, &op.range.start);
            let to = offset(before, &op.range.end);
            text.splice(from..to, op.replacement.chars());
        }
        self.editors[i].buffer = text.into_iter().collect();
    }

    // The client.

    fn client_step(&mut self, i: usize, event: Event, dies_after: Option<usize>) {
        let Some(process) = &mut self.processes[i] else {
            return;
        };
        let actions = process.client.step(event);
        process.client.assert_kept_texts();
        trace!("  client {i} (dies after {dies_after:?}): {actions:?}");
        let n = dies_after.map_or(actions.len(), |n| n.min(actions.len()));
        let is_typed = |a: &Action| {
            matches!(
                a,
                Action::Journal {
                    record: Record::Typed { .. },
                    ..
                }
            )
        };
        if i < N_EDITORS
            && actions.iter().take(n).any(is_typed)
            && !actions[n..].iter().any(is_typed)
        {
            // It is the whole text.
            self.editors[i].unjournaled.clear();
        }
        for action in actions.into_iter().take(n) {
            self.perform(i, action);
        }
        if dies_after.is_some() {
            self.kill_client(i);
        }
    }

    /// A journal is not made with text that another one is to send, as a kill can come right
    /// after. Only as it is made: later an editor may type what another deleted, before the
    /// journal of the one who typed it first is gone.
    fn assert_not_typed_elsewhere(&self, made: &str) {
        let typed = |records: &Vec<Record>| -> BTreeSet<char> {
            let journal = Journal::read(records.clone()).expect("a journal that can be read");
            let typed = Client::typed_of(&journal);
            typed
                .chars()
                .filter(|c| self.chars.contains_key(c))
                .collect()
        };
        let own = typed(&self.journals[made]);
        for (tab, records) in self.journals.iter().filter(|(tab, _)| *tab != made) {
            let twice = own.intersection(&typed(records)).next().copied();
            assert_eq!(
                twice, None,
                "doubled: {made} is made with what {tab} is to send"
            );
        }
    }

    fn perform(&mut self, i: usize, action: Action) {
        let round_trip = |record: &Record| -> Record {
            let line = serde_json::to_string(record).expect("serialize");
            serde_json::from_str(&line).expect("deserialize")
        };
        match action {
            Action::Journal { tab, record } => {
                let number = self.processes[i].as_ref().expect("alive").number;
                assert_eq!(self.locks.get(&tab), Some(&number), "not its journal");
                let journal = self.journals.get_mut(&tab).expect("a journal to append to");
                journal.push(round_trip(&record));
            }
            Action::Rewrite { tab, record } => {
                self.log.push(format!("opened {tab}"));
                let number = self.processes[i].as_ref().expect("alive").number;
                self.locks.insert(tab.clone(), number);
                let records = vec![round_trip(&record)];
                if self.journals.insert(tab.clone(), records).is_none() {
                    self.assert_not_typed_elsewhere(&tab);
                }
            }
            Action::Forget { tab } => {
                self.forgot.insert(
                    tab.clone(),
                    format!(
                        "by {} left={}",
                        if i < N_EDITORS { "own" } else { "left" },
                        i >= N_EDITORS
                    ),
                );
                self.journals.remove(&tab);
                self.locks.remove(&tab);
            }
            Action::Daemon { id, message } => {
                let connection = &mut self.processes[i].as_mut().expect("alive").connection;
                if connection.id.is_some() {
                    connection.up.push_back((id, message));
                }
            }
            Action::Patch(message) => {
                let message = serde_json::from_str(&message).expect("JSON");
                self.perform(i, Action::Plugin(message));
            }
            Action::Plugin(message) => {
                if i < N_EDITORS && self.editors[i].is_alive {
                    self.editors[i].inbox.push_back(message);
                }
            }
            // `Retry` is always among what may happen.
            Action::RetryLater => {}
            Action::Rename { from, tab } => {
                let number = self.processes[i].as_ref().expect("alive").number;
                assert_eq!(self.locks.remove(&from), Some(number), "not its journal");
                self.locks.insert(tab.clone(), number);
                let journal = self.journals.remove(&from).expect("a journal to move");
                self.journals.insert(tab, journal);
            }
            Action::Trash { uri, text, .. } => {
                trace!("KEPT AS A COPY {text:?}");
                if i < N_EDITORS {
                    assert!(
                        self.editors[i].restored.is_some(),
                        "client {i} threw away {uri}: {text}"
                    );
                    self.n_copied += 1;
                } else {
                    // What that editor deleted and the daemon never heard of stays in the document.
                    let document = self.doc_text();
                    let pid = self.left_by[&i];
                    for (c, fate) in &mut self.chars {
                        fate.is_either |= fate.deleted_by.contains(&pid) && document.contains(*c);
                    }
                }
                self.copies.push(text);
            }
            Action::Offline if self.daemon.is_up => {
                self.client_step(i, Event::NoOffline("a daemon runs".into()), None);
            }
            Action::Offline if self.n_locked_steps > 0 || self.rng.random_bool(0.3) => {
                // A daemon that starts or ends has the store.
                if self.n_locked_steps == 0 {
                    self.n_locked_steps = self.rng.random_range(1..60);
                }
                trace!("BUSY for client {i}");
                self.client_step(i, Event::Busy, None);
            }
            Action::Offline => {
                trace!("OFFLINE save by client {i}");
                self.start_daemon();
                self.daemon.offline_for = Some(i);
            }
            Action::OfflineDone => {
                if self.daemon.offline_for == Some(i) {
                    self.kill_daemon();
                }
                // The client ends that connection itself, and hears no more of it.
                if let Some(process) = &mut self.processes[i]
                    && let Some(id) = std::mem::take(&mut process.connection).id
                {
                    self.daemon.connections.remove(&id);
                }
            }
            Action::Exit => self.end_process(i),
        }
    }

    fn client_reads_plugin(&mut self, i: usize, dies_after: Option<usize>) {
        if i >= N_EDITORS {
            return;
        }
        let Some((id, mut message, letters)) = self.editors[i].out.pop_front() else {
            // The end of stdin, after all else.
            if !self.editors[i].is_alive {
                self.client_step(i, Event::EditorGone, dies_after);
            }
            return;
        };
        if let FromPlugin::Open {
            tab,
            restored: Some(old),
            ..
        } = &mut message
            && self.journals.contains_key(tab)
            && !self.locks.contains_key(tab)
            && !self.journals.contains_key(old)
        {
            old.clone_from(tab);
        }
        let wanted = match &message {
            FromPlugin::Open {
                restored: Some(tab),
                ..
            }
            | FromPlugin::Open {
                tab,
                resume: Some(_),
                ..
            }
            | FromPlugin::UnreadableResume { tab, .. } => Some(tab.clone()),
            _ => None,
        };
        let number = self.processes[i].as_ref().map(|p| p.number);
        let journal = wanted.zip(number).and_then(|(tab, number)| {
            // Another client may hold it, to send what was left.
            if self.locks.get(&tab).is_some_and(|holder| *holder != number) {
                return None;
            }
            let records = self.journals.get(&tab)?.clone();
            self.locks.insert(tab, number);
            Some(Box::new(
                Journal::read(records).expect("a journal that can be read"),
            ))
        });
        self.editors[i].unjournaled.extend(letters);
        let event = Event::Plugin {
            id,
            message,
            journal,
        };
        self.client_step(i, event, dies_after);
    }

    fn client_reads_daemon(&mut self, i: usize, dies_after: Option<usize>) {
        let Some(process) = &mut self.processes[i] else {
            return;
        };
        let Some(message) = process.connection.down.pop_front() else {
            return;
        };
        let event = match message {
            Down::Connected => Event::Connected,
            Down::Answer(id, result) => Event::Answer { id, result },
            Down::Edit(uri, revision, delta) => Event::Patch {
                uri,
                revision: revision as u64,
                delta,
            },
            Down::Disconnected => {
                process.connection = Connection::default();
                Event::Disconnected
            }
        };
        self.client_step(i, event, dies_after);
    }

    fn connect(&mut self, i: usize) {
        if !self.daemon.is_up || self.daemon.offline_for.is_some_and(|only| only != i) {
            return;
        }
        let Some(process) = &mut self.processes[i] else {
            return;
        };
        if process.connection.id.is_some() || !process.connection.down.is_empty() {
            return;
        }
        self.n_connections += 1;
        process.connection.id = Some(self.n_connections);
        process.connection.down.push_back(Down::Connected);
        let config = AppConfig {
            base_dir: self.dir.clone(),
            ..Default::default()
        };
        let editor = EditorConnection::new(self.n_connections.to_string(), config);
        self.daemon.connections.insert(self.n_connections, editor);
    }

    fn end_process(&mut self, i: usize) {
        if let Some(process) = self.processes[i].take() {
            self.locks.retain(|_, number| *number != process.number);
        }
    }

    fn kill_client(&mut self, i: usize) {
        trace!("KILL client {i}");
        let had_the_daemon = self.daemon.offline_for == Some(i);
        let Some(process) = self.processes[i].take() else {
            return;
        };
        self.locks.retain(|_, number| *number != process.number);
        if i < N_EDITORS && !self.editors[i].is_alive {
            let editor = &mut self.editors[i];
            let mut letters: Vec<char> = editor.out.drain(..).flat_map(|(.., l)| l).collect();
            letters.append(&mut editor.unjournaled);
            self.either(letters);
        }
        let connection = process.connection;
        if let Some(id) = connection.id {
            // What it had sent may still be read.
            let n = self.rng.random_range(0..=connection.up.len());
            for (request, message) in connection.up.into_iter().take(n) {
                if self.daemon.connections.contains_key(&id) {
                    self.daemon_takes(id, request, &message);
                }
            }
            self.daemon.connections.remove(&id);
        }
        if had_the_daemon {
            self.kill_daemon();
        }
    }

    /// The editor quits without saving: what the daemon does not have may be gone.
    fn quit_editor(&mut self, i: usize) {
        let close = FromPlugin::Close {
            tab: self.editors[i].tab.clone(),
            discard: true,
            drop: false,
        };
        self.send(i, None, close, vec![]);
        while self.processes[i].is_some() && !self.editors[i].out.is_empty() {
            self.client_reads_plugin(i, None);
        }
        let had_restores = std::mem::replace(&mut self.restores, false);
        let text = self.doc_text();
        let pid = self.editors[i].pid;
        for c in self.editors[i].buffer.chars() {
            if !text.contains(c)
                && let Some(fate) = self.chars.get_mut(&c)
            {
                fate.is_either = true;
            }
        }
        for (c, fate) in &mut self.chars {
            fate.is_either |= fate.deleted_by.contains(&pid) && text.contains(*c);
        }
        self.kill_editor(i);
        self.restores = had_restores;
    }

    fn kill_editor(&mut self, i: usize) {
        trace!("KILL editor {i} {:?}", self.editors[i].buffer);
        let editor = &mut self.editors[i];
        editor.is_alive = false;
        // A tab that was never shared has no name that the plugin kept.
        if self.restores && (editor.opened_with.is_none() || editor.restored.is_some()) {
            // Until `opened`, the plugin goes on naming the tab that it came from.
            let tab = editor
                .restored
                .clone()
                .unwrap_or_else(|| editor.tab.clone());
            // As VS Code: written some time ago, or as the buffer is now.
            let backup = editor.backup.take().filter(|_| self.rng.random_bool(0.7));
            let backup = backup.unwrap_or_else(|| editor.buffer.clone());
            self.backups.insert(i, (tab, backup));
        }
        let mut letters = std::mem::take(&mut editor.untold);
        // What no client could read ends with the editor, also an undo that brought text back.
        if std::mem::take(&mut editor.is_unreadable) {
            for c in &letters {
                self.chars.get_mut(c).expect("typed").is_either = true;
            }
        }
        // Without a client, what it has not read is gone with the editor.
        if self.processes[i].is_none() {
            letters.extend(editor.out.drain(..).flat_map(|(.., letters)| letters));
            letters.append(&mut editor.unjournaled);
        }
        self.either(letters);
    }

    fn either(&mut self, letters: Vec<char>) {
        for c in letters {
            let fate = self.chars.get_mut(&c).expect("typed");
            fate.died = true;
            // Whether a deletion that was never reported counts is not told.
            fate.is_either |= !fate.deleted_by.is_empty();
        }
    }

    /// A later client of the folder sends what an ended editor left.
    fn take_left(&mut self) {
        if self.daemon.offline_for.is_some() {
            return;
        }
        let Some(i) = (N_EDITORS..N_EDITORS + N_LEFT).find(|i| self.processes[*i].is_none()) else {
            return;
        };
        if !self.daemon.is_up {
            return;
        }
        // Also not while the ended editor's own client still reads what it was sent.
        let kept: Vec<u32> = (0..N_EDITORS)
            .filter(|j| self.editors[*j].is_alive || self.processes[*j].is_some())
            .map(|j| self.editors[j].pid)
            .collect();
        let resuming: Vec<&String> = (self.editors.iter())
            .filter(|e| e.is_alive)
            .filter_map(|e| e.restored.as_ref())
            .collect();
        let left = self.journals.iter().find_map(|(tab, records)| {
            let journal =
                Box::new(Journal::read(records.clone()).expect("a journal that can be read"));
            // What a restoring editor's journal has sent stays for its backup.
            let is_wanted = resuming.contains(&tab) || journal.restores() && journal.is_all_sent();
            let is_left =
                !kept.contains(&journal.pid()) && !self.locks.contains_key(tab) && !is_wanted;
            is_left.then(|| (tab.clone(), journal))
        });
        if let Some((tab, journal)) = left {
            self.n_clients += 1;
            let name = format!("client{}", self.n_clients);
            self.left_by.insert(i, journal.pid());
            let (client, actions) = Client::for_left(name, tab, *journal, false);
            self.processes[i] = Some(Process {
                number: self.n_clients,
                client,
                connection: Connection::default(),
            });
            for action in actions {
                self.perform(i, action);
            }
            self.connect(i);
        }
    }

    // The daemon.

    fn daemon_reads(&mut self, i: usize) {
        let Some(process) = &mut self.processes[i] else {
            return;
        };
        let Some(id) = process.connection.id else {
            return;
        };
        let Some((request, message)) = process.connection.up.pop_front() else {
            return;
        };
        self.daemon_takes(id, request, &message);
    }

    fn put(&mut self, id: usize, message: Down) {
        let processes = self.processes.iter_mut().flatten();
        for process in processes {
            if process.connection.id == Some(id) {
                process.connection.down.push_back(message);
                return;
            }
        }
    }

    fn notify(&mut self, id: usize, messages: Vec<ToEditor>) {
        for message in messages {
            if let ToEditor::Edit {
                uri,
                revision,
                delta,
            } = message
            {
                self.put(id, Down::Edit(uri, revision, delta));
            }
        }
    }

    /// As `daemon.rs` does.
    fn daemon_takes(&mut self, id: usize, request: Option<u64>, message: &ToDaemon) {
        let result = self.daemon_reacts(id, message);
        trace!(
            "daemon takes from {id}: {message:?} -> {result:?}; doc {:?}",
            self.doc_text()
        );
        let (answer, messages) = match result {
            Ok((value, messages)) => (Ok(value), messages),
            Err(why) => (Err(why), vec![]),
        };
        if let Some(request) = request {
            self.put(id, Down::Answer(request, answer));
        }
        self.notify(id, messages);
        self.write_file();
    }

    fn daemon_reacts(
        &mut self,
        id: usize,
        message: &ToDaemon,
    ) -> Result<(Value, Vec<ToEditor>), String> {
        let success = json!("success");
        match message {
            ToDaemon::DaemonWriter { .. } => {
                return Ok((json!({"namedEdits": 1}), vec![]));
            }
            ToDaemon::Applied {
                session, version, ..
            } => {
                assert!(*version, "the client asks for the version");
                let forgotten = self.daemon.named.asked(session, path(), id);
                self.forget(forgotten);
                let answer = Applied::answer(self.daemon.applied.get(session));
                return Ok((answer, vec![]));
            }
            ToDaemon::Open {
                session: Some(session),
                ..
            } => {
                let known = self.daemon.applied.contains_key(session);
                if !self.daemon.named.may_open(session, known) {
                    return Err("not the next message of its session".into());
                }
            }
            ToDaemon::Save { .. } => return Ok((json!("success"), vec![])),
            ToDaemon::Edit { session, n, .. } => {
                if let (Some(session), Some(n)) = (session, n) {
                    let last = self.daemon.applied.get(session).map(|applied| applied.n);
                    if !(self.daemon.named).may_edit(session, *n, last, &path(), id) {
                        let connection = self.daemon.connections.get_mut(&id);
                        connection.expect("open").invalidate_file(&path());
                        return Err("not the next message of its session".into());
                    }
                }
            }
            _ => {}
        }
        let connection = self.daemon.connections.get_mut(&id).expect("open");
        let (inside, mut messages) = connection
            .message_from_editor(true, message)
            .map_err(|error| error.message)?;
        match &inside {
            ComponentMessage::Open { content, .. } => {
                if let ToDaemon::Open {
                    session: Some(session),
                    ..
                } = message
                {
                    let forgotten = self.daemon.named.opened(session, path(), id);
                    self.forget(forgotten);
                    self.daemon.applied.insert(session.clone(), applied(0));
                }
                let shared = self.doc_text();
                let is_named = matches!(
                    message,
                    ToDaemon::Open {
                        session: Some(_),
                        ..
                    }
                );
                let known = match message {
                    ToDaemon::Open {
                        version: Some(version),
                        ..
                    } => self.daemon.doc.since_version(&path(), content, version),
                    _ => None,
                };
                let deltas = known.unwrap_or_else(|| {
                    let diff = if is_named {
                        crate::types::kept_diff
                    } else {
                        crate::types::checked_diff
                    };
                    let chunks = diff(content, &shared);
                    if content.as_str() == shared {
                        vec![]
                    } else {
                        vec![chunks.into()]
                    }
                });
                for delta in deltas {
                    let update = ComponentMessage::Edit {
                        file_path: path(),
                        delta,
                    };
                    let connection = self.daemon.connections.get_mut(&id).expect("open");
                    messages.extend(connection.message_from_inside(&update));
                }
            }
            ComponentMessage::Close { .. } => {
                let forgotten = self.daemon.named.closed(&path(), id);
                self.forget(forgotten);
            }
            ComponentMessage::Edit { delta, .. } => {
                self.daemon
                    .doc
                    .apply_delta_to_doc(delta, &path())
                    .map_err(|error| error.to_string())?;
                if let ToDaemon::Edit {
                    session: Some(session),
                    n: Some(n),
                    ..
                } = message
                {
                    self.daemon.applied.insert(session.clone(), applied(*n));
                }
                self.broadcast(Some(id), &inside);
            }
            ComponentMessage::Cursor { .. } => {}
        }
        if matches!(
            inside,
            ComponentMessage::Open { .. } | ComponentMessage::Edit { .. }
        ) {
            self.note_sent(id, &messages);
        }
        Ok((success, messages))
    }

    fn forget(&mut self, sessions: Vec<String>) {
        for session in sessions {
            self.daemon.applied.remove(&session);
        }
    }

    /// As the daemon's `note_sent`.
    fn note_sent(&mut self, id: usize, messages: &[ToEditor]) {
        let Some(session) = self.daemon.named.session_of(&path(), id) else {
            return;
        };
        let text = self.daemon.connections.get(&id);
        let text = text.and_then(|connection| connection.server_text(&path()));
        let is_current = text == Some(self.doc_text().as_str());
        let heads = is_current.then(|| {
            let heads = self.daemon.doc.get_heads();
            heads.iter().map(ToString::to_string).collect()
        });
        let deltas = messages.iter().filter_map(|message| match message {
            ToEditor::Edit { delta, .. } => Some(delta.clone()),
            ToEditor::Cursor { .. } => None,
        });
        let Some(applied) = self.daemon.applied.get_mut(&session) else {
            return;
        };
        applied.sent(heads, deltas);
    }

    fn broadcast(&mut self, except: Option<usize>, message: &ComponentMessage) {
        let ids: Vec<usize> = self.daemon.connections.keys().copied().collect();
        for id in ids {
            if Some(id) != except {
                let connection = self.daemon.connections.get_mut(&id).expect("open");
                let messages = connection.message_from_inside(message);
                self.note_sent(id, &messages);
                self.notify(id, messages);
            }
        }
    }

    fn daemon_reads_peer(&mut self) {
        let Some(message) = self.from_peer.pop_front() else {
            return;
        };
        let patches = self
            .daemon
            .doc
            .receive_sync_message_log_patches(message, &mut self.daemon_state);
        for effect in PatchEffect::from_crdt_patches(&patches) {
            if let PatchEffect::FileChange(delta) = effect {
                let message = ComponentMessage::Edit {
                    file_path: delta.file_path,
                    delta: delta.delta,
                };
                self.broadcast(None, &message);
            }
        }
        self.write_file();
        trace!("DAEMON merged peer; {:?}", self.doc_text());
    }

    fn kill_daemon(&mut self) {
        self.daemon.offline_for = None;
        trace!("KILL daemon");
        self.daemon.is_up = false;
        self.daemon.connections.clear();
        self.daemon.named = NamedEdits::new();
        self.to_peer.clear();
        self.from_peer.clear();
        self.daemon_state = SyncState::new();
        self.peer_state = SyncState::new();
        for process in self.processes.iter_mut().flatten() {
            let connection = &mut process.connection;
            if connection.id.take().is_some() {
                connection.up.clear();
                // What was on its way may still arrive.
                let n = self.rng.random_range(0..=connection.down.len());
                connection.down.truncate(n);
                connection.down.push_back(Down::Disconnected);
            }
        }
    }

    fn start_daemon(&mut self) {
        // Another program may have written the file meanwhile.
        let on_disk = fs::read_to_string(self.file_path()).expect("file");
        if on_disk != self.daemon.file {
            let heads = self.daemon.file_heads.clone();
            let file = &self.daemon.file;
            crate::files::merge_file_into(&mut self.daemon.doc, &path(), file, heads, &on_disk);
        }
        self.daemon.is_up = true;
        self.write_file();
        trace!("DAEMON starts; {:?}", self.doc_text());
    }

    fn write_as_a_program(&mut self) {
        trace!("PROGRAM writes");
        let mut text: Vec<char> = fs::read_to_string(self.file_path())
            .expect("file")
            .chars()
            .collect();
        let places = boundaries(&text);
        let at = places[self.rng.random_range(0..places.len())];
        let (word, c) = self.new_word();
        self.finished.insert(word);
        let mut view = View::default();
        self.observe(&mut view, &String::from_iter(&text));
        self.act(&mut view, &text, at, 0, &[c, '\n']);
        text.splice(at..at, [c, '\n']);
        let text: String = text.into_iter().collect();
        fs::write(self.file_path(), text).expect("write");
    }

    fn sync_step(&mut self) {
        if !self.daemon.is_up || self.daemon.offline_for.is_some() {
            return;
        }
        match self.rng.random_range(0..4) {
            0 => {
                if let Some(m) = self
                    .daemon
                    .doc
                    .generate_sync_message(&mut self.daemon_state)
                {
                    self.to_peer.push_back(m);
                }
            }
            1 => {
                if let Some(m) = self.peer.generate_sync_message(&mut self.peer_state) {
                    self.from_peer.push_back(m);
                }
            }
            2 => {
                if let Some(m) = self.to_peer.pop_front() {
                    let _ = self
                        .peer
                        .receive_sync_message_log_patches(m, &mut self.peer_state);
                }
            }
            _ => self.daemon_reads_peer(),
        }
    }

    fn step(&mut self) {
        self.n_locked_steps = self.n_locked_steps.saturating_sub(1);
        self.observe_all();
        let mut i = self.rng.random_range(0..N_EDITORS);
        // Only then are the seeds of the other test what they were.
        // Mostly after a pause, when all typing has been reported.
        if self.restores
            && self.editors[i].is_alive
            && self.rng.random_bool(0.04)
            && (!self.editors[i].is_unreported || self.rng.random_bool(0.1))
        {
            self.editors[i].backup = Some(self.editors[i].buffer.clone());
        }
        let dies = self
            .rng
            .random_bool(0.01)
            .then(|| self.rng.random_range(0..4));
        let choice = self.rng.random_range(0..100);
        self.log.push(format!("{i} {choice} {dies:?}"));
        let is_alive = self.editors[i].is_alive;
        let has_client = self.processes[i].is_some();
        // A third of the pipes' and sockets' steps are those of the clients without an editor.
        if (38..85).contains(&choice) && self.rng.random_bool(0.2) {
            i = N_EDITORS + self.rng.random_range(0..N_LEFT);
        }
        let is_silent = self.silent.contains(&self.log.len());
        if is_silent {
            self.type_while_silent();
            // Its own: what it types, reads and does, and its death.
            if i == 0 && matches!(choice, 0..38 | 85 | 97..) {
                return;
            }
        }
        match choice {
            0..10 if is_alive => self.type_in_editor(i),
            10..13 if is_alive => self.delete_in_editor(i),
            13..15 if is_alive => self.undo_in_editor(i),
            15..24 if is_alive && self.editors[i].is_unreported => self.report(i),
            24..38 if is_alive && has_client => self.plugin_reads(i),
            38..52 => self.client_reads_plugin(i, dies),
            52..66 => self.client_reads_daemon(i, dies),
            66..80 => self.daemon_reads(i),
            80..84 => self.connect(i),
            84 => self.client_step(i, Event::Retry, None),
            85 if is_alive && has_client && !self.daemon.is_up => {
                let tab = self.editors[i].tab.clone();
                self.send(
                    i,
                    Some(json!(7)),
                    FromPlugin::Save { tab, text: None },
                    vec![],
                );
            }
            85..93 => self.sync_step(),
            93 => self.type_at_peer(),
            94 if self.daemon.offline_for.is_none() && self.rng.random_bool(0.4) => {
                if self.daemon.is_up {
                    self.kill_daemon();
                } else {
                    self.start_daemon();
                }
            }
            95 if !self.daemon.is_up => self.start_daemon(),
            96 if !self.daemon.is_up => self.write_as_a_program(),
            97 if is_alive && self.rng.random_bool(0.4) => self.kill_client(i),
            98 if is_alive && !has_client => self.resume(i),
            98 if !is_alive && !has_client => self.start_editor(i),
            99 if is_alive && self.rng.random_bool(if self.restores { 0.5 } else { 0.1 }) => {
                if self.rng.random_bool(0.5) {
                    self.quit_editor(i);
                } else {
                    self.kill_editor(i);
                }
            }
            99 => self.take_left(),
            _ => {}
        }
    }

    fn restart_if_composing(&mut self) {
        let is_composing = |p: &Process| p.client.is_composing();
        if self.restarts_composing && self.processes[0].as_ref().is_some_and(is_composing) {
            self.kill_client(0);
            if self.editors[0].is_alive {
                self.resume(0);
            }
        }
    }

    /// What the peer typed reaches the client of the silent editor, which gets at most 1 patch.
    fn type_while_silent(&mut self) {
        if self.daemon.is_up && self.rng.random_bool(0.3) {
            // At times in several places: then the daemon's patch is of several too.
            for _ in 0..self.rng.random_range(1..4) {
                self.type_at_peer();
            }
            self.sync_peer_fully_and_tell_editors();
        }
        while self.processes[0]
            .as_ref()
            .is_some_and(|p| !p.connection.down.is_empty())
        {
            self.client_reads_daemon(0, None);
        }
        let editor = &self.editors[0];
        let tab = editor.tab.as_str();
        // Those of an earlier turn were crossed by a change that was still on its way.
        let is_patch = |m: &&Value| {
            m["method"] == "patch"
                && m["params"]["tab"] == tab
                && m["params"]["turn"] == editor.turn
        };
        let n_waiting = editor.inbox.iter().filter(is_patch).count();
        assert!(
            n_waiting <= 1,
            "{n_waiting} patches wait for a silent editor"
        );
    }

    fn is_at_rest(&self) -> bool {
        let quiet = |p: &Process| {
            p.connection.id.is_some() && p.connection.up.is_empty() && p.connection.down.is_empty()
        };
        self.editors
            .iter()
            .all(|e| e.is_alive && e.out.is_empty() && e.inbox.is_empty() && !e.is_unreported)
            && (self.processes[..N_EDITORS].iter()).all(|p| p.as_ref().is_some_and(quiet))
            && self.processes[N_EDITORS..].iter().all(Option::is_none)
    }

    /// No more typing or deaths: all goes on until nothing is left to do.
    fn rest(&mut self) {
        self.n_locked_steps = 0;
        if self.daemon.offline_for.is_some() {
            self.kill_daemon();
        }
        if !self.daemon.is_up {
            self.start_daemon();
        }
        for round in 0.. {
            // A client reads 1 message of the daemon per round, and a long run leaves many.
            assert!(round < 3 * N_STEPS, "no rest: {:?}", self.stuck());
            for i in 0..N_EDITORS {
                if !self.editors[i].is_alive {
                    while self.processes[i].is_some() {
                        self.connect(i);
                        self.client_reads_plugin(i, None);
                        self.client_reads_daemon(i, None);
                        self.daemon_reads(i);
                    }
                    self.start_editor(i);
                } else if self.processes[i].is_none() {
                    self.resume(i);
                }
                self.connect(i);
                self.client_step(i, Event::Retry, None);
                self.plugin_reads(i);
                if self.editors[i].is_unreported {
                    self.report(i);
                }
                while !self.editors[i].out.is_empty() {
                    self.client_reads_plugin(i, None);
                }
                self.client_reads_daemon(i, None);
                self.daemon_reads(i);
                self.plugin_reads(i);
            }
            self.take_left();
            for i in N_EDITORS..N_EDITORS + N_LEFT {
                self.connect(i);
                self.client_reads_daemon(i, None);
                self.daemon_reads(i);
            }
            self.sync_peer_fully_and_tell_editors();
            let n_due = self.journals.iter().filter(|(tab, records)| {
                let journal = Journal::read((*records).clone()).expect("a journal");
                self.locks.contains_key(*tab) || !(journal.restores() && journal.is_all_sent())
            });
            if self.is_at_rest() && n_due.count() == N_EDITORS {
                break;
            }
        }
    }

    fn sync_peer_fully_and_tell_editors(&mut self) {
        for _ in 0..8 {
            if let Some(m) = self
                .daemon
                .doc
                .generate_sync_message(&mut self.daemon_state)
            {
                self.to_peer.push_back(m);
            }
            while let Some(m) = self.to_peer.pop_front() {
                let _ = self
                    .peer
                    .receive_sync_message_log_patches(m, &mut self.peer_state);
            }
            if let Some(m) = self.peer.generate_sync_message(&mut self.peer_state) {
                self.from_peer.push_back(m);
            }
            while !self.from_peer.is_empty() {
                self.daemon_reads_peer();
            }
        }
    }

    fn stuck(&self) -> String {
        let editors = self
            .editors
            .iter()
            .map(|e| (e.is_alive, e.out.len(), e.inbox.len(), e.is_unreported));
        let clients = self.processes.iter().map(|p| {
            p.as_ref().map(|p| {
                (
                    p.connection.id,
                    p.connection.up.len(),
                    p.connection.down.len(),
                )
            })
        });
        format!(
            "{:?} {:?} {:?}",
            editors.collect::<Vec<_>>(),
            clients.collect::<Vec<_>>(),
            self.journals.keys().collect::<Vec<_>>()
        )
    }

    fn judge(&self) -> Result<(), String> {
        let text = self.doc_text();
        let Some(Content::String(peer)) = self.peer.current_file_content(&path()) else {
            return Err("the peer has no file".into());
        };
        if *peer != text {
            return Err(format!("peer {peer:?} is not {text:?}"));
        }
        for (i, editor) in self.editors.iter().enumerate() {
            if editor.buffer != text {
                return Err(format!("editor {i} {:?} is not {text:?}", editor.buffer));
            }
        }
        let chars: Vec<char> = text.chars().collect();
        for (c, fate) in &self.chars {
            let n = chars.iter().filter(|d| *d == c).count();
            let is_deleted = !fate.deleted_by.is_empty();
            let is_either = fate.is_either || fate.died;
            if n > fate.restored_by.len().max(1) {
                return Err(format!("{c} doubled in {text:?}"));
            }
            let is_kept = n == 0 && self.copies.iter().any(|copy| copy.contains(*c));
            if !is_either && !is_kept && (n == 0) != is_deleted {
                let what = if is_deleted { "returned" } else { "lost" };
                return Err(format!("{c} {what} in {text:?}"));
            }
        }
        for sentence in &self.sentences {
            // What undo put back may be anywhere beside what others typed at that place meanwhile.
            let at = sentence
                .iter()
                .filter(|c| self.chars[c].restored_by.is_empty());
            let at: Vec<usize> = at
                .filter_map(|c| chars.iter().position(|d| d == c))
                .collect();
            if at.windows(2).any(|pair| pair[1] < pair[0]) {
                return Err(format!("{sentence:?} out of order in {text:?}"));
            }
        }
        let is_twice = |c: &char| self.chars[c].restored_by.len() > 1;
        for word in self.words.iter().filter(|w| !w.iter().any(is_twice)) {
            if is_torn(word, &chars) && !self.is_torn_without_session(word, &chars) {
                let word: String = word.iter().collect();
                return Err(format!("{word} torn in {text:?}"));
            }
        }
        Ok(())
    }
}

/// Whether something stands between the characters of the word that are there.
fn is_torn(word: &[char], text: &[char]) -> bool {
    let at = word.iter().filter_map(|c| text.iter().position(|d| d == c));
    let at: Vec<usize> = at.collect();
    at.windows(2).any(|pair| pair[1] != pair[0] + 1)
}

/// `restored`: with editors that restore, how many texts they brought back, and of how many a copy
/// was made.
fn run(
    seed: u64,
    n_steps: usize,
    tally: Option<&mut (usize, usize)>,
    ends_in_patch: f64,
    silent: Range<usize>,
    restarts_composing: bool,
    unreadable: f64,
) -> Result<(), String> {
    let restores = tally.is_some();
    let dir = tempfile::tempdir_in("/dev/shm")
        .or_else(|_| tempfile::tempdir())
        .expect("directory");
    let base = dir.path().canonicalize().expect("canonical");
    trace!("{}", base.display());
    let played = std::panic::catch_unwind(move || {
        // A change's hash covers its time, and the hashes order the heads.
        crate::document::test_clock::fix(1_700_000_000);
        let mut world = World::new(seed, base);
        world.restores = restores;
        world.ends_in_patch = ends_in_patch;
        world.silent = silent;
        world.restarts_composing = restarts_composing;
        world.unreadable = unreadable;
        for i in 0..N_EDITORS {
            world.start_editor(i);
        }
        for _ in 0..n_steps {
            world.step();
            world.restart_if_composing();
        }
        // All is mended in the end.
        world.unreadable = 0.0;
        world.rest();
        let judged = world.judge();
        trace!("JUDGED {judged:?}");
        (judged, world.n_restored, world.n_copied)
    });
    let played = played.map(|(judged, n_restored, n_copied)| {
        if let Some(sum) = tally {
            sum.0 += n_restored;
            sum.1 += n_copied;
        }
        judged
    });
    played.unwrap_or_else(|panic| {
        let text = panic.downcast_ref::<String>().cloned();
        let text = text.or_else(|| panic.downcast_ref::<&str>().map(|s| (*s).to_string()));
        Err(text.unwrap_or_default())
    })
}

#[test]
fn every_typed_character_survives_deaths_and_delays_exactly_once() {
    check(false);
}

#[test]
fn what_an_editor_brings_back_is_neither_doubled_nor_undoes_what_others_deleted() {
    check(true);
}

fn check(restores: bool) {
    let mut tally = (0, 0);
    let seeds = std::env::var("SIM_SEEDS").ok().and_then(|seeds| {
        let (from, to) = seeds.split_once("..")?;
        Some(from.parse().ok()?..to.parse().ok()?)
    });
    let mut kinds: BTreeMap<&str, Vec<(u64, String)>> = BTreeMap::new();
    let also = if seeds.is_some() || restores {
        &[][..]
    } else {
        &ALSO
    };
    for seed in seeds.unwrap_or(0..300).chain(also.iter().copied()) {
        if let Err(why) = run(
            seed,
            N_STEPS,
            restores.then_some(&mut tally),
            0.0,
            0..0,
            false,
            0.0,
        ) {
            let kind = ["doubled", "returned", "torn"]
                .into_iter()
                .find(|kind| why.contains(kind));
            let kind = kind.unwrap_or("other");
            if restores && kind == "torn" && TORN_RESTORED.contains(&seed) {
                continue;
            }
            kinds.entry(kind).or_default().push((seed, why));
        }
    }
    if restores {
        eprintln!("SIM restored {} of which copied {}", tally.0, tally.1);
    }
    for (kind, seeds) in &kinds {
        let seeds: Vec<u64> = seeds.iter().map(|(seed, _)| *seed).collect();
        eprintln!("{kind}: {seeds:?}");
    }
    assert!(kinds.is_empty(), "{kinds:?}");
}

#[test]
fn an_editor_that_ends_while_a_patch_is_unanswered_doubles_nothing() {
    let failed: Vec<(u64, String)> = (0..100)
        .filter_map(|seed| {
            Some((
                seed,
                run(seed, N_STEPS, None, 0.05, 0..0, false, 0.0).err()?,
            ))
        })
        .collect();
    assert!(failed.is_empty(), "{failed:?}");
}

#[test]
fn an_editor_that_is_silent_for_very_long_gets_what_it_missed_as_1_patch() {
    let (torn, failed): (Vec<_>, Vec<_>) = (0..100)
        .filter_map(|seed| {
            Some((
                seed,
                run(seed, 3 * N_STEPS, None, 0.0, 100..1200, false, 0.0).err()?,
            ))
        })
        .partition(|(_, why)| why.contains(" torn in "));
    assert!(failed.is_empty(), "{failed:?}");
    assert!(torn.len() <= MAX_TORN_AFTER_SILENCE, "{torn:?}");
}

#[test]
fn a_client_that_ends_whenever_patches_wait_goes_on_from_its_journal() {
    let (torn, failed): (Vec<_>, Vec<_>) = (0..600)
        .filter_map(|seed| {
            let (n_steps, silent) = if seed < 500 {
                (N_STEPS, 0..0)
            } else {
                (3 * N_STEPS, 100..1200)
            };
            Some((
                seed,
                run(seed, n_steps, None, 0.0, silent, true, 0.0).err()?,
            ))
        })
        .partition(|(_, why)| why.contains(" torn in "));
    assert!(failed.is_empty(), "{failed:?}");
    // A known limit of the protocol (`docs/editor-session.md`).
    assert!(torn.len() <= 5, "{torn:?}");
}

/// The simulation rarely has a connection end while a patch is on its way to the editor.
#[test]
fn a_new_daemon_is_asked_only_once_no_patch_is_on_its_way() {
    let mut client = Client::new("c".into());
    let mut n_asked = 0;
    let mut step = |event| {
        let actions = client.step(event);
        let is_ask = |a: &&Action| {
            matches!(
                a,
                Action::Daemon {
                    message: ToDaemon::Applied { .. },
                    ..
                }
            )
        };
        n_asked += actions.iter().filter(is_ask).count();
        n_asked
    };
    let plugin = |message| Event::Plugin {
        id: None,
        message,
        journal: None,
    };
    let answer = |id| Event::Answer {
        id,
        result: Ok(json!({"namedEdits": 1})),
    };
    let tab = || "t".to_string();
    step(plugin(FromPlugin::Open {
        tab: tab(),
        uri: "file:///f".into(),
        text: String::new(),
        resume: None,
        restored: None,
    }));
    step(Event::Connected);
    step(answer(1));
    step(answer(2));
    let delta = serde_json::from_value(json!([{"range": {"start": {"line": 0, "character": 0},
        "end": {"line": 0, "character": 0}}, "replacement": "x"}]));
    step(Event::Patch {
        uri: "file:///f".into(),
        revision: 0,
        delta: delta.expect("a delta"),
    });
    step(Event::Disconnected);
    step(Event::Connected);
    assert_eq!(step(answer(3)), 0, "while the patch is on its way");
    let applied = FromPlugin::Applied {
        tab: tab(),
        seen: 1,
    };
    assert_eq!(step(plugin(applied)), 1);
}

/// The client drops the journal of a tab that it stops, and the buffer may never be saved.
#[test]
fn a_tab_stopped_with_unsent_typing_gets_a_copy() {
    let saved = json!({"All": {"uri": "file:///f", "pid": 1, "base": "", "log": [], "pending": [],
        "turn": 0, "seen": 0, "session": null, "folded": 0, "since": 0, "version": null,
        "opened": true, "closing": false}});
    let typed = json!({"Typed": {"splice": {"from": 0, "n_deleted": 0, "insert": "typed"},
        "turn": 1}});
    let records = [saved, typed].map(|it| serde_json::from_value(it).expect("a record"));
    let mut client = Client::new("c".into());
    client.step(Event::Plugin {
        id: None,
        message: FromPlugin::Open {
            tab: "t".into(),
            uri: "file:///f".into(),
            text: "typed".into(),
            resume: Some(Resume { turn: 1, seen: 0 }),
            restored: None,
        },
        journal: Some(Box::new(Journal::read(records).expect("a journal"))),
    });
    let actions = client.step(Event::NoJournal {
        tab: "t".into(),
        why: "the disk is full".into(),
    });
    assert!(
        matches!(
            &actions[..],
            [Action::Plugin(_), Action::Trash { text, .. }, Action::Forget { .. }]
                if text == "typed"
        ),
        "{actions:?}"
    );
}

/// The simulation has no 2 saves of a tab wait for a daemon at once.
#[test]
fn saves_that_waited_for_a_daemon_are_answered_in_their_order() {
    let mut client = Client::new("c".into());
    let plugin = |id, message| Event::Plugin {
        id,
        message,
        journal: None,
    };
    let answer = |id| Event::Answer {
        id,
        result: Ok(json!({"namedEdits": 1})),
    };
    let open = FromPlugin::Open {
        tab: "t".into(),
        uri: "file:///f".into(),
        text: String::new(),
        resume: None,
        restored: None,
    };
    client.step(plugin(None, open));
    client.step(Event::Connected);
    client.step(answer(1));
    client.step(answer(2));
    let n_saves = 8;
    for n in 0..n_saves {
        let save = FromPlugin::Save {
            tab: "t".into(),
            text: None,
        };
        client.step(plugin(Some(json!(n)), save));
    }
    // The daemon ends before it answers them; the next one is asked again.
    client.step(Event::Disconnected);
    let mut actions = VecDeque::from(client.step(Event::Connected));
    let mut answered = vec![];
    while let Some(action) = actions.pop_front() {
        match action {
            Action::Daemon { id: Some(id), .. } => actions.extend(client.step(answer(id))),
            Action::Plugin(message) if message["result"].is_object() => {
                answered.push(message["id"].as_u64().expect("the id of a save"));
            }
            _ => {}
        }
    }
    assert_eq!(answered, (0..n_saves).collect::<Vec<_>>());
}

/// The daemon that the client ran for a save is stopping: the next save must not go to it.
#[test]
fn a_save_after_an_offline_save_runs_a_daemon_again() {
    let mut client = Client::new("c".into());
    let plugin = |id, message| Event::Plugin {
        id,
        message,
        journal: None,
    };
    let answer = |id| Event::Answer {
        id,
        result: Ok(json!({"namedEdits": 1})),
    };
    let tab = || "t".to_string();
    let open = FromPlugin::Open {
        tab: tab(),
        uri: "file:///f".into(),
        text: String::new(),
        resume: None,
        restored: None,
    };
    client.step(plugin(None, open));
    // The hello, then the open of a first daemon, which goes away.
    client.step(Event::Connected);
    client.step(answer(1));
    client.step(answer(2));
    client.step(Event::Disconnected);
    let save = |n| {
        let save = FromPlugin::Save {
            tab: tab(),
            text: None,
        };
        plugin(Some(json!(n)), save)
    };
    let is_offline = |actions: &[Action]| actions.iter().any(|a| matches!(a, Action::Offline));
    assert!(is_offline(&client.step(save(1))));
    let mut asked = vec![client.step(Event::Connected)];
    let mut done = false;
    while let Some(actions) = asked.pop() {
        for action in actions {
            match action {
                Action::Daemon { id: Some(id), .. } => asked.push(client.step(answer(id))),
                Action::OfflineDone => done = true,
                _ => {}
            }
        }
    }
    assert!(done, "the save did not end");
    assert!(is_offline(&client.step(save(2))));
    // Another has the store: the save waits, and is tried again later.
    let waits = client.step(Event::Busy);
    assert!(matches!(waits[..], [Action::RetryLater]), "{waits:?}");
    assert!(is_offline(&client.step(Event::Retry)));
}

/// A session of which edit `n` is applied, at a version that `note_sent` still tells.
fn applied(n: u64) -> Applied {
    let version = Some(crate::editor_protocol::Version::default());
    let at = 0;
    Applied { n, at, version }
}

/// A failure that a seed finds can be run again, and counts before and after a change compare.
#[test]
fn a_seed_fixes_its_whole_run() {
    let trace_of = |seed, restores: bool| {
        RECORDED.set(Some(vec![]));
        let mut tally = (0, 0);
        let result = run(
            seed,
            N_STEPS,
            restores.then_some(&mut tally),
            0.0,
            0..0,
            false,
            0.0,
        );
        let mut trace = RECORDED.take().expect("recorded");
        // Each run has a directory of its own.
        let dir = trace.remove(0);
        for line in &mut trace {
            *line = line.replace(&dir, "DIR");
        }
        trace.push(format!("{result:?} {tally:?}"));
        trace
    };
    let first: Vec<_> = (0..8)
        .flat_map(|seed| [(seed, false), (seed, true)])
        .map(|(seed, restores)| (seed, restores, trace_of(seed, restores)))
        .collect();
    // The changes of the second runs are made at another time.
    std::thread::sleep(std::time::Duration::from_millis(1100));
    let mut differing = vec![];
    for (seed, restores, first) in first {
        let second = trace_of(seed, restores);
        let n = first
            .iter()
            .zip(&second)
            .take_while(|(a, b)| a == b)
            .count();
        if n < first.len() || n < second.len() {
            let cut =
                |it: Option<&String>| it.map(|line| line.chars().take(600).collect::<String>());
            let at = (cut(first.get(n)), cut(second.get(n)));
            differing.push((seed, restores, n, at));
        }
    }
    assert!(differing.is_empty(), "{:#?}", differing.first());
}

/// A client with 1 shared tab `t` of `file:///f`, driven by hand.
struct Driven(Client);

impl Driven {
    fn new(text: &str) -> Self {
        let mut driven = Self(Client::new("c".into()));
        driven.plugin(FromPlugin::Open {
            tab: "t".into(),
            uri: "file:///f".into(),
            text: text.into(),
            resume: None,
            restored: None,
        });
        driven.0.step(Event::Connected);
        driven.answer(1, json!({"namedEdits": 1}));
        driven.answer(2, json!({}));
        driven
    }

    fn plugin(&mut self, message: FromPlugin) -> Vec<Action> {
        self.0.step(Event::Plugin {
            id: None,
            message,
            journal: None,
        })
    }

    /// What the plugin is told, but for patches.
    fn told(&mut self, message: FromPlugin) -> Vec<Value> {
        let said = |action| match action {
            Action::Plugin(message) => Some(message),
            _ => None,
        };
        self.plugin(message).into_iter().filter_map(said).collect()
    }

    fn answer(&mut self, id: u64, result: Value) -> Vec<Action> {
        self.0.step(Event::Answer {
            id,
            result: Ok(result),
        })
    }

    /// Another's `insert` at the start of `line`, made after `revision` edits of the client.
    fn patch(&mut self, revision: u64, line: usize, insert: &str) -> Vec<Action> {
        let at = json!({"line": line, "character": 0});
        let delta = json!([{"range": {"start": at, "end": at}, "replacement": insert}]);
        self.0.step(Event::Patch {
            uri: "file:///f".into(),
            revision,
            delta: serde_json::from_value(delta).expect("a delta"),
        })
    }

    fn applied(&mut self, seen: u64) -> Vec<Action> {
        self.plugin(FromPlugin::Applied {
            tab: "t".into(),
            seen,
        })
    }

    fn change(&mut self, text: &str) -> Vec<Action> {
        self.plugin(FromPlugin::Change {
            tab: "t".into(),
            text: Some(text.into()),
            region: None,
            point: None,
        })
    }

    fn cursor(&mut self, uri: &str) -> Vec<Action> {
        self.0
            .step(Event::Cursor(json!({"userid": "u", "uri": uri})))
    }
}

fn n_patches(actions: &[Action]) -> usize {
    let patches = actions.iter().filter(|a| matches!(a, Action::Patch(_)));
    patches.count()
}

fn cursors_of(actions: &[Action]) -> Vec<&str> {
    fn uri(action: &Action) -> Option<&str> {
        match action {
            Action::Plugin(message) if message["method"] == "cursor" => {
                message["params"]["uri"].as_str()
            }
            _ => None,
        }
    }
    actions.iter().filter_map(uri).collect()
}

/// The revision and the delta of each edit sent to the daemon.
fn edits_of(actions: &[Action]) -> Vec<(usize, Value)> {
    let edit = |action| match action {
        &Action::Daemon {
            message:
                ToDaemon::Edit {
                    revision,
                    ref delta,
                    ..
                },
            ..
        } => Some((revision, serde_json::to_value(delta).expect("JSON"))),
        _ => None,
    };
    actions.iter().filter_map(edit).collect()
}

#[test]
fn joined_patches_count_as_the_daemons_in_the_next_edit_and_open() {
    let mut driven = Driven::new("");
    for insert in ["x", "y", "z"] {
        driven.patch(0, 0, insert);
    }
    assert_eq!(n_patches(&driven.applied(1)), 1);
    driven.applied(2);
    let edits = edits_of(&driven.change("zyxq"));
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0].0, 3, "3 patches of the daemon are in the text");

    let mut driven = Driven::new("");
    for insert in ["x", "y", "z"] {
        driven.patch(0, 0, insert);
    }
    driven.applied(1);
    driven.applied(2);
    driven.0.step(Event::Disconnected);
    driven.0.step(Event::Connected);
    let asked = driven.answer(3, json!({"namedEdits": 1}));
    let id = asked.iter().find_map(|action| match *action {
        Action::Daemon {
            id,
            message: ToDaemon::Applied { .. },
        } => id,
        _ => None,
    });
    let ahead = vec![json!([]); 3];
    let answer = json!({"n": 0, "version": {"heads": [], "ahead": ahead}});
    let opened = driven.answer(id.expect("asked"), answer);
    let version = opened.iter().find_map(|action| match action {
        Action::Daemon {
            message: ToDaemon::Open { version, .. },
            ..
        } => version.as_ref(),
        _ => None,
    });
    let n_ahead = version.expect("named").ahead.len();
    assert_eq!(n_ahead, 0, "all that the daemon sent is in the text");
}

#[test]
fn what_waited_before_a_change_is_nothing_after_it() {
    let mut driven = Driven::new("one\n");
    driven.patch(0, 0, "aaaa\n");
    driven.patch(0, 0, "bbbb\n");
    driven.change("one\nq\n");
    assert_eq!(n_patches(&driven.applied(0)), 0, "crossed by the change");

    let mut driven = Driven::new("one\n");
    driven.patch(0, 0, "aaaa\n");
    driven.patch(0, 0, "bbbb\n");
    driven.change("one\nq\n");
    // Where it goes is told by the text after the change, not by what waited.
    assert_eq!(n_patches(&driven.patch(1, 1, "z")), 1);
    driven.applied(1);
    let edits = edits_of(&driven.change("one\nzq\n!"));
    let end = json!({"line": 2, "character": 0});
    let typed = json!([{"range": {"start": end, "end": end}, "replacement": "!"}]);
    assert_eq!(
        edits,
        [(1, typed)],
        "the daemon sends the 2 crossed ones anew"
    );
}

#[test]
fn a_cursor_waits_for_the_text_it_is_in_unless_its_person_has_moved_on() {
    for is_typed in [false, true] {
        let mut driven = Driven::new("");
        driven.patch(0, 0, "x");
        assert!(cursors_of(&driven.cursor("file:///f")).is_empty(), "held");
        let after = if is_typed {
            driven.change("q")
        } else {
            driven.applied(1)
        };
        assert_eq!(cursors_of(&after), ["file:///f"]);
    }
    let mut driven = Driven::new("");
    driven.patch(0, 0, "x");
    driven.cursor("file:///f");
    assert_eq!(cursors_of(&driven.cursor("file:///g")), ["file:///g"]);
    let after = driven.applied(1);
    assert!(cursors_of(&after).is_empty(), "the person is in g");
}

fn turns_of_patches(actions: &[Action]) -> Vec<u64> {
    let turn = |action: &Action| match action {
        Action::Patch(message) => {
            let message: Value = serde_json::from_str(message).ok()?;
            message["params"]["turn"].as_u64()
        }
        _ => None,
    };
    actions.iter().filter_map(turn).collect()
}

#[test]
fn nothing_goes_into_a_text_that_is_not_known_until_it_is_reported_whole() {
    let unreadable = || FromPlugin::Unreadable {
        tab: "t".into(),
        from: 2,
        line: 1,
    };
    let mut driven = Driven::new("a\nb\n");
    let said = driven.told(unreadable());
    assert_eq!(said[0]["params"], json!({"tab": "t", "line": 3}));
    let line_1 = FromPlugin::Unreadable {
        tab: "t".into(),
        from: 0,
        line: 0,
    };
    assert!(
        driven.told(line_1).is_empty(),
        "said once, whatever the line"
    );
    assert_eq!(n_patches(&driven.patch(0, 0, "x")), 0);
    let region = Region {
        from: 0,
        n: 0,
        text: String::new(),
        length: 4,
    };
    let only_part = FromPlugin::Change {
        tab: "t".into(),
        text: None,
        region: Some(region),
        point: None,
    };
    assert_eq!(driven.told(only_part)[0]["method"], "resend");
    // Mended as it was: the daemon hears of an edit, and sends anew what did not go. It is for the
    // editor's 4th turn, as the 2 reports that could not be read and the `resend` count.
    let mended = FromPlugin::Change {
        tab: "t".into(),
        text: Some("a\nb\n".into()),
        region: None,
        point: None,
    };
    assert_eq!(driven.told(mended), [] as [Value; 0]);
    assert_eq!(turns_of_patches(&driven.patch(1, 0, "x")), [4]);
}

/// A known limit: what is typed over several reports that could not be read comes as 1 change, and a
/// diff of that can tear a word.
#[test]
fn reports_that_cannot_be_read_lose_nothing_and_double_nothing() {
    let (torn, other): (Vec<_>, Vec<_>) = (0..600)
        .filter_map(|seed| {
            Some((
                seed,
                run(seed, N_STEPS, None, 0.0, 0..0, false, 0.05).err()?,
            ))
        })
        .partition(|(_, why)| why.contains("torn"));
    assert!(other.is_empty(), "{other:#?}");
    assert!(torn.len() <= 5, "{torn:#?}");
}
