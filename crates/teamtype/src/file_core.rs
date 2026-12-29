// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Pure rules of one shared file: what to do after a look at the disk, and what a restart finds.
//!
//! 🧑 "find the smallest set of simple rules that covers every case, instead of adding a special
//! rule per bug"
//!
//! Written in the Verus subset: this very file compiles with plain `cargo` and is verified by
//! `verus` (`verification/inplace/check_file.sh`). Design: `docs/file-store.md`.
//!
//! What is proved, for every order of the steps of the daemon, a kill, failed saves, and other
//! programs that save in several steps, keep files open, copy the folder or delete staged files
//! (the model below the code):
//! - each outside change is merged exactly once, from the text it was made from, whether it is in
//!   the shared file or in one that the daemon took out of its place (`exact`, `watch_is_exact`)
//! - a restart leaves out a change only if the document has that very text, or a copy of it is
//!   made (`accounted`)
//! - what the daemon deletes was merged and saved, and nobody can write it (`drop_loses_nothing`)
//! - from any kill, one quiet look ends in `Clean` (`recovers`)
//!
//! Assumed of the caller (`files.rs`), and tested by its simulation:
//! - a look says what is there; `quiet` only if no program is in the middle of a save
//! - an [`Act`] runs only after the state and the document it belongs to are saved together
//! - `Event::Place::shared` and `Event::Staged::new` are the text the document has then
//! - what merging does with the texts (`files.rs`, compared there with an independent model)
//! - the files have what programs wrote to them, as after any kill; a power cut can undo some of that:
//!   then `Files::check_after_power_cut` comes first, of which nothing is proved
// Verus takes neither closures in `map_or` nor `is_empty` here.
#![expect(clippy::len_zero, clippy::option_if_let_else)]
use vstd::prelude::*;

verus! {

/// The bytes of a file; `None`: no file.
pub type Content = Option<Vec<u8>>;

/// A name of the daemon's own, which is exchanged with the shared file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Staged {
    pub name: u64,
    /// The identity of the file that moves: the one made there, or, if nothing was made because the
    /// shared file is to go, the shared file.
    pub id: u64,
}

/// What is saved about one shared file. The saved document has all text up to `base`.
#[derive(Debug, PartialEq, Eq)]
pub enum State {
    /// The file was `base` when it last counted.
    Clean { base: Content },
    /// The file may have been exchanged for the staged one, which holds `new`.
    Intent { base: Content, new: Content, staged: Staged },
}

/// What a look at a name found.
#[derive(Debug, Default, PartialEq, Eq)]
pub enum Look {
    /// Not looked, or it could not be told: Git runs, the shared directory or a disk in it is
    /// gone, an I/O error.
    #[default]
    Unknown,
    Nothing,
    File { id: u64, bytes: Vec<u8> },
    /// Something whose bytes cannot be read: a link, a directory, a file without permission.
    Strange { id: u64 },
}

#[derive(Debug, PartialEq, Eq)]
pub enum Event {
    /// A look at the shared file, while the document has `shared` for it. `quiet`: nobody is in
    /// the middle of changing it. `joining`: a first join that has not yet received everything.
    Place { look: Look, quiet: bool, shared: Content, joining: bool },
    /// `new` is staged, and nothing exchanged yet.
    Staged { new: Content, staged: Staged },
    /// The system said that the exchange happened.
    Exchanged,
    /// Nobody said whether it happened: looks at both names.
    Both { stage: Look, place: Look, quiet: bool },
}

/// An outside change to merge into the document: `outside` was made from `base`.
#[derive(Debug, PartialEq, Eq)]
pub struct Merge {
    pub base: Content,
    pub outside: Content,
}

/// What to do on the disk, once the new state is saved together with the document.
#[derive(Debug, PartialEq, Eq)]
pub enum Act {
    Nothing,
    /// Look again when it may be quiet. Nothing changed.
    Wait,
    /// Write `new` under a name of the daemon's own, then report `Event::Staged`.
    Stage { new: Content },
    /// Exchange the staged file and the shared one in one step.
    Exchange,
    /// What has this name now was made from `base`: `watch` it. At once, not on the disk.
    Watch { name: u64, base: Content },
    /// Move the file next to it, under a free name: it is this user's, not yet shared.
    SetAside,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Step {
    pub state: State,
    /// Taken into the document in memory at once.
    pub merge: Option<Merge>,
    /// It cannot be told what the contents were made from: each gets a file of its own in the
    /// document, and the user is told. They are the bases in `state` and `Act::Watch`.
    pub unsure: bool,
    pub act: Act,
}

/// What to do about a file that was taken out of the place of a shared one.
#[derive(Debug, PartialEq, Eq)]
pub enum Watched {
    /// Look again later.
    Keep,
    /// Merge it from its base; its content is its new base.
    Changed(Merge),
    /// Everything of it is in the document: forget it, save, then delete it.
    Forget,
}

fn same_bytes(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// `a == b`, in time linear in their length.
pub fn same(a: &Content, b: &Content) -> (r: bool)
    ensures r == (text(*a) == text(*b)),
{
    match (a, b) {
        (Some(a), Some(b)) => same_bytes(a.as_slice(), b.as_slice()),
        (None, None) => true,
        _ => false,
    }
}

fn copy(a: &Content) -> (r: Content)
    ensures text(r) == text(*a),
{
    match a {
        Some(a) => {
            let r = a.clone();
            assert(r@ =~= a@);
            Some(r)
        }
        None => None,
    }
}

/// Whether the look found a file with this identity.
fn is(look: &Look, id: u64) -> (r: bool)
    ensures r == (seen_id(*look) == Some(id)),
{
    match look {
        Look::File { id: found, .. } | Look::Strange { id: found } => *found == id,
        _ => false,
    }
}

/// Whether the look found this content.
fn holds(look: &Look, content: &Content) -> (r: bool)
    ensures r == (is_told(*look) && seen(*look) == text(*content)),
{
    match (look, content) {
        (Look::Nothing, None) => true,
        (Look::File { bytes, .. }, Some(content)) => same_bytes(bytes.as_slice(), content.as_slice()),
        _ => false,
    }
}

fn content(look: Look) -> (r: Content)
    ensures text(r) == seen(look),
{
    match look {
        Look::File { bytes, .. } => Some(bytes),
        _ => None,
    }
}

fn step_to(state: State, act: Act) -> (r: Step)
    ensures r == (Step { state, merge: None, unsure: false, act }),
{
    Step { state, merge: None, unsure: false, act }
}

/// The one decision about a shared file. Linear in the size of the contents; copies them only when
/// another program changed the file or the daemon writes it.
pub fn step(state: State, event: Event) -> (r: Step)
    ensures
        // safety, in every world in which the event is true
        forall|w: World| #![trigger inv(w)] inv(w) && w.mem.state == claim(state) && truthful(event, w)
            ==> exact(event, w, r) && accounted(event, w, r) && inv(decided(event, w, r)),
        // nothing changes while a program is in the middle of a save
        r.act == Act::Wait ==> claim(r.state) == claim(state) && r.merge is None,
        // an event that does not belong to the state changes nothing
        (state is Clean && (event is Both || event is Exchanged)) || (state is Intent && (event is Place
            || event is Staged)) ==> r.state == state && r.merge is None && r.act is Nothing,
        r.merge is Some || r.unsure ==> is_quiet(event),
        // progress
        state is Clean ==> (event matches Event::Staged { new, staged } ==> r.act == Act::Exchange
            && claim(r.state) == (Claim::Intent {
            base: claim(state).base(),
            new: text(new),
            staged,
        })),
        state is Intent && event is Exchanged ==> r.state is Clean && r.act is Watch,
        state is Intent ==> (event matches Event::Both { stage, place, quiet } ==> (r.state is Clean
            && r.act is Watch) || stage is Unknown || !is_told(place) || !quiet),
        state is Clean ==> (event matches Event::Place { look, quiet, shared, joining } ==> ({
            let base = claim(state).base();
            let first = joining && base is None;
            &&& !is_told(look) ==> r.act is Nothing && r.state == state
            // a file that has the base needs no wait: the document gets on the disk
            &&& is_told(look) && seen(look) == base && !(first && text(shared) is None) ==> (if text(
                shared,
            ) == base {
                r.act is Nothing
            } else if base is None && !quiet {
                r.act is Wait
            } else {
                r.act matches Act::Stage { new } && text(new) == text(shared)
            }) && r.merge is None
            // a joiner's own differing file is never merged into the shared one, nor lost
            &&& r.act is SetAside ==> first && quiet && r.state == state && r.merge is None
            &&& first && text(shared) is Some && seen(look) is Some && seen(look)->0.len() > 0
                && seen(look) != text(shared) ==> r.act is SetAside || r.act is Wait
            // any other content counts once it is quiet
            &&& is_told(look) && quiet && !first ==> claim(r.state) == (Claim::Clean { base: seen(look) })
        })),
        r.act is Exchange ==> event is Staged,
{
    let r = match (state, event) {
        (State::Clean { base }, Event::Place { look, quiet, shared, joining }) => {
            placed(base, look, quiet, shared, joining)
        }
        (State::Clean { base }, Event::Staged { new, staged }) => step_to(
            State::Intent { base, new, staged },
            Act::Exchange,
        ),
        (State::Intent { base, new, staged }, Event::Exchanged) => step_to(
            State::Clean { base: new },
            Act::Watch { name: staged.name, base },
        ),
        (State::Intent { base, new, staged }, Event::Both { stage, place, quiet }) => {
            settle(base, new, staged, stage, place, quiet)
        }
        (state, _) => step_to(state, Act::Nothing),
    };
    proof {
        assert forall|w: World| #![trigger inv(w)]
            inv(w) && w.mem.state == claim(state) && truthful(event, w) implies exact(event, w, r)
            && accounted(event, w, r) && inv(decided(event, w, r)) by {
            decision_is_safe(event, w, r);
        }
    }
    r
}

/// The file was `base`, and the document has `shared`.
fn placed(base: Content, look: Look, quiet: bool, shared: Content, joining: bool) -> (r: Step)
    ensures
        ({
            let (b, p, s) = (text(base), seen(look), text(shared));
            let first = joining && b is None;
            let same_state = State::Clean { base };
            if !is_told(look) || first && s is None {
                r == (Step { state: same_state, merge: None, unsure: false, act: Act::Nothing })
            } else if p == b {
                &&& claim(r.state) == (Claim::Clean { base: b })
                &&& r.merge is None && !r.unsure
                &&& s == b ==> r.act == Act::Nothing
                &&& s != b && b is None && !quiet ==> r.act == Act::Wait
                &&& s != b && (b is Some || quiet) ==> (r.act matches Act::Stage { new } && text(new) == s)
            } else if !quiet {
                r == (Step { state: same_state, merge: None, unsure: false, act: Act::Wait })
            } else if first && p is Some && p->0.len() > 0 && p != s {
                r == (Step { state: same_state, merge: None, unsure: false, act: Act::SetAside })
            } else {
                &&& claim(r.state) == (Claim::Clean { base: p })
                &&& r.act == Act::Nothing && !r.unsure
                &&& r.merge matches Some(m) && text(m.base) == b && text(m.outside) == p
            }
        }),
{
    let first = joining && base.is_none();
    if matches!(look, Look::Unknown | Look::Strange { .. }) || first && shared.is_none() {
        return step_to(State::Clean { base }, Act::Nothing);
    }
    if holds(&look, &base) {
        let act = if same(&shared, &base) {
            Act::Nothing
        } else if base.is_none() && !quiet {
            // A program may have renamed its file away for a moment.
            Act::Wait
        } else {
            Act::Stage { new: shared }
        };
        return step_to(State::Clean { base }, act);
    }
    if !quiet {
        return step_to(State::Clean { base }, Act::Wait);
    }
    let own = match &look {
        Look::File { bytes, .. } => bytes.len() > 0,
        _ => false,
    };
    if first && own && !holds(&look, &shared) {
        return step_to(State::Clean { base }, Act::SetAside);
    }
    let place = content(look);
    let outside = copy(&place);
    Step {
        state: State::Clean { base: place },
        merge: Some(Merge { base, outside }),
        unsure: false,
        act: Act::Nothing,
    }
}

/// Whether the exchange happened, from what is at both names; never from what is missing.
fn settle(base: Content, new: Content, staged: Staged, stage: Look, place: Look, quiet: bool) -> (r: Step)
    ensures
        settled(text(base), text(new), staged, stage, place, quiet, r),
{
    let name = staged.name;
    let removal = new.is_none();
    if matches!(stage, Look::Unknown) || matches!(place, Look::Unknown) {
        return step_to(State::Intent { base, new, staged }, Act::Wait);
    }
    // The file that moves is still where it was.
    let not_moved = if removal { is(&place, staged.id) } else { is(&stage, staged.id) };
    // It is where it was to go, or what it took the place of is where that went.
    let moved = if removal { is(&stage, staged.id) } else {
        is(&place, staged.id) || holds(&stage, &base) && base.is_some()
    };
    if not_moved {
        return step_to(State::Clean { base }, Act::Watch { name, base: new });
    }
    if moved {
        return step_to(State::Clean { base: new }, Act::Watch { name, base });
    }
    if !quiet || matches!(place, Look::Strange { .. }) {
        return step_to(State::Intent { base, new, staged }, Act::Wait);
    }
    // Identities say nothing: the folder was copied, or another file is there. The very content
    // of either side does.
    let known_stage = matches!(stage, Look::Nothing | Look::Strange { .. }) || holds(&stage, &new)
        || holds(&stage, &base);
    if known_stage && (holds(&place, &new) || holds(&place, &base)) {
        let watched = if holds(&stage, &new) { copy(&new) } else { copy(&base) };
        let base = if holds(&place, &new) { new } else { base };
        return step_to(State::Clean { base }, Act::Watch { name, base: watched });
    }
    // Keep every version, undo nothing.
    Step {
        state: State::Clean { base: content(place) },
        merge: None,
        unsure: true,
        act: Act::Watch { name, base: content(stage) },
    }
}

/// The decision about a file that was taken out of the place of a shared one, and was last merged
/// as `base`. `may_go`: it was kept for long enough, and nobody has it open to write; asked before
/// the look.
pub fn watch(base: &Content, look: Look, quiet: bool, may_go: bool) -> (r: Watched)
    ensures
        r matches Watched::Changed(m) ==> quiet && look is File && text(m.base) == text(*base)
            && text(m.outside) == seen(look) && text(m.base) != text(m.outside),
        r is Forget ==> look is Nothing || may_go && (look is Strange || look is File && seen(look) == text(
            *base,
        )),
        // progress
        look is Nothing ==> r is Forget,
        may_go && (look is Strange || look is File && seen(look) == text(*base)) ==> r is Forget,
        look is File && quiet && seen(look) != text(*base) ==> r is Changed,
{
    match look {
        Look::Unknown => Watched::Keep,
        Look::Nothing => Watched::Forget,
        Look::Strange { .. } => if may_go { Watched::Forget } else { Watched::Keep },
        Look::File { .. } => if holds(&look, base) {
            if may_go { Watched::Forget } else { Watched::Keep }
        } else if quiet {
            Watched::Changed(Merge { base: copy(base), outside: content(look) })
        } else {
            Watched::Keep
        },
    }
}

// ---------------------------------------------------------------------------------------------
// The model: one shared file, the staged ones, the daemon's memory, the store, other programs.

pub type Text = Option<Seq<u8>>;

pub open spec fn text(c: Content) -> Text {
    match c {
        Some(bytes) => Some(bytes@),
        None => None,
    }
}

pub enum Claim {
    Clean { base: Text },
    Intent { base: Text, new: Text, staged: Staged },
}

impl Claim {
    pub open spec fn base(self) -> Text {
        match self {
            Claim::Clean { base } => base,
            Claim::Intent { base, .. } => base,
        }
    }
}

pub open spec fn claim(s: State) -> Claim {
    match s {
        State::Clean { base } => Claim::Clean { base: text(base) },
        State::Intent { base, new, staged } => Claim::Intent { base: text(base), new: text(new), staged },
    }
}

pub open spec fn seen(look: Look) -> Text {
    match look {
        Look::File { id, bytes } => Some(bytes@),
        _ => None,
    }
}

pub open spec fn seen_id(look: Look) -> Option<u64> {
    match look {
        Look::File { id, .. } => Some(id),
        Look::Strange { id } => Some(id),
        _ => None,
    }
}

pub open spec fn is_told(look: Look) -> bool {
    look is Nothing || look is File
}

pub open spec fn is_quiet(event: Event) -> bool {
    match event {
        Event::Place { quiet, .. } => quiet,
        Event::Both { quiet, .. } => quiet,
        _ => false,
    }
}

/// What is in one place, and every text that somebody meant it to have since the daemon put a text
/// there: each one was made from the one before it.
pub ghost struct Line {
    pub key: nat,
    /// The identity of the file, if there is one now.
    pub id: Option<u64>,
    pub texts: Seq<Text>,
    /// What is there now: in the middle of a save anything, or nothing; else the last text.
    pub now: Text,
    /// A program is in the middle of a save.
    pub busy: bool,
    /// A program may have it open to write.
    pub open: bool,
    /// Its bytes cannot be read.
    pub strange: bool,
}

/// The daemon's memory, or the store: the state, the files it watches with their bases, and up to
/// which of the texts of each line its document has everything (a line it says nothing about:
/// only the first, the daemon's own).
pub ghost struct Side {
    pub state: Claim,
    pub watched: Map<u64, Text>,
    pub merged: Map<nat, nat>,
}

pub ghost struct World {
    pub place: Line,
    pub staged: Map<u64, Line>,
    /// The names for which the exchange happened.
    pub exchanged: Set<u64>,
    pub mem: Side,
    pub saved: Side,
    /// Greater than every key.
    pub next: nat,
}

pub open spec fn upto(side: Side, l: Line) -> nat {
    if side.merged.dom().contains(l.key) { side.merged[l.key] } else { 0 }
}

/// The last text of the line of which the document has everything.
pub open spec fn had(side: Side, l: Line) -> Text {
    l.texts[upto(side, l) as int]
}

pub open spec fn all_merged(side: Side, l: Line) -> bool {
    had(side, l) == l.texts.last()
}

/// Nothing can be lost with it any more.
pub open spec fn done_with(side: Side, l: Line) -> bool {
    !l.open && (l.strange || all_merged(side, l))
}

pub open spec fn line_ok(l: Line, next: nat) -> bool {
    &&& l.texts.len() > 0
    &&& l.key < next
    &&& l.id is None <==> l.now is None
    &&& l.id is None ==> !l.strange
    &&& !l.busy ==> l.now == l.texts.last()
}

pub open spec fn names(side: Side, name: u64) -> bool {
    ||| side.watched.dom().contains(name)
    ||| side.state matches Claim::Intent { staged, .. } && staged.name == name
}

/// What the side says is true, and everything else that is staged can go.
pub open spec fn side_ok(side: Side, w: World) -> bool {
    &&& forall|key: nat| #[trigger] side.merged.dom().contains(key) ==> key < w.next
    &&& upto(side, w.place) < w.place.texts.len()
    &&& forall|n: u64| #[trigger] w.staged.dom().contains(n) ==> upto(side, w.staged[n])
        < w.staged[n].texts.len()
    &&& forall|n: u64| #[trigger] w.staged.dom().contains(n) && !names(side, n) ==> done_with(
        side,
        w.staged[n],
    )
    &&& forall|n: u64| #[trigger] w.staged.dom().contains(n) && side.watched.dom().contains(n)
        ==> w.staged[n].strange || had(side, w.staged[n]) == side.watched[n]
    &&& match side.state {
        Claim::Clean { base } => had(side, w.place) == base,
        Claim::Intent { base, new, staged } => {
            let (n, s) = (staged.name, w.staged[staged.name]);
            &&& base != new
            &&& !side.watched.dom().contains(n)
            &&& if w.exchanged.contains(n) {
                &&& had(side, w.place) == new
                &&& w.staged.dom().contains(n) ==> had(side, s) == base
                &&& new is Some && w.staged.dom().contains(n) ==> s.id != Some(staged.id)
                &&& new is None ==> w.place.id != Some(staged.id)
            } else {
                &&& had(side, w.place) == base
                &&& w.staged.dom().contains(n) ==> new is Some && s.texts == seq![new] && !s.busy
                    && !s.open && !s.strange
                &&& new is Some ==> w.place.id != Some(staged.id)
            }
        },
    }
}

pub open spec fn inv(w: World) -> bool {
    &&& line_ok(w.place, w.next)
    &&& forall|n: u64| #[trigger] w.staged.dom().contains(n) ==> line_ok(w.staged[n], w.next)
        && w.staged[n].key != w.place.key && w.staged[n].id is Some && (!w.staged[n].open
        ==> !w.staged[n].busy)
    &&& forall|n: u64, m: u64| #[trigger] w.staged.dom().contains(n) && #[trigger] w.staged.dom().contains(m)
        && n != m ==> w.staged[n].key != w.staged[m].key
    &&& side_ok(w.mem, w)
    &&& side_ok(w.saved, w)
}

pub open spec fn tells(look: Look, l: Line) -> bool {
    match look {
        Look::Unknown => true,
        Look::Nothing => l.id is None,
        Look::File { id, bytes } => l.id == Some(id) && l.now == Some(bytes@) && !l.strange,
        Look::Strange { id } => l.id == Some(id) && l.strange,
    }
}

pub open spec fn tells_staged(look: Look, w: World, name: u64) -> bool {
    if w.staged.dom().contains(name) { tells(look, w.staged[name]) } else {
        look is Unknown || look is Nothing
    }
}

/// The event says what is so in the world.
pub open spec fn truthful(event: Event, w: World) -> bool {
    match event {
        Event::Place { look, quiet, .. } => tells(look, w.place) && (quiet ==> !w.place.busy),
        Event::Staged { new, staged } => {
            let s = w.staged[staged.name];
            &&& w.mem.state.base() != text(new)
            &&& !w.exchanged.contains(staged.name)
            &&& !names(w.mem, staged.name)
            &&& if new is Some {
                &&& w.staged.dom().contains(staged.name)
                &&& s.texts == seq![text(new)]
                &&& !s.busy && !s.open && !s.strange
                &&& !w.mem.merged.dom().contains(s.key)
                &&& s.id == Some(staged.id)
                &&& w.place.id != s.id
            } else {
                !w.staged.dom().contains(staged.name)
            }
        },
        Event::Exchanged => w.mem.state matches Claim::Intent { staged, .. } ==> w.exchanged.contains(
            staged.name,
        ),
        Event::Both { stage, place, quiet } => w.mem.state matches Claim::Intent { staged, .. } ==> {
            &&& tells(place, w.place)
            &&& tells_staged(stage, w, staged.name)
            &&& quiet ==> !w.place.busy && (w.staged.dom().contains(staged.name)
                ==> !w.staged[staged.name].busy)
        },
    }
}

/// Exactly once, from the right text: a step merges what the shared file has beyond the document,
/// all of it, and nothing else.
pub open spec fn exact(event: Event, w: World, r: Step) -> bool {
    r.merge matches Some(m) ==> {
        &&& event is Place
        &&& text(m.base) == had(w.mem, w.place)
        &&& text(m.outside) == w.place.texts.last()
        &&& text(m.base) != text(m.outside)
    }
}

/// A look at both names never merges. It passes over a change only if the text is one that the
/// document has, or a copy is made of it.
pub open spec fn accounted(event: Event, w: World, r: Step) -> bool {
    match (w.mem.state, r.act) {
        (Claim::Intent { base, new, staged }, Act::Watch { name, base: watched }) => {
            let s = w.staged[name];
            &&& claim(r.state).base() != had(w.mem, w.place) ==> r.unsure || w.place.texts.last() == base
                || w.place.texts.last() == new
            &&& w.staged.dom().contains(name) && text(watched) != had(w.mem, s) ==> s.strange || r.unsure
                || s.texts.last() == base || s.texts.last() == new
        },
        _ => true,
    }
}

/// `merged` after the document is said to have `base` of this line: as before, if that is so, or
/// else all of the line.
pub open spec fn now_had(side: Side, l: Line, base: Text) -> Map<nat, nat> {
    if had(side, l) == base { side.merged } else {
        side.merged.insert(l.key, (l.texts.len() - 1) as nat)
    }
}

/// The world after the step is taken in memory.
pub open spec fn decided(event: Event, w: World, r: Step) -> World {
    let placed = if claim(r.state) is Clean {
        Side { merged: now_had(w.mem, w.place, claim(r.state).base()), ..w.mem }
    } else {
        w.mem
    };
    let side = match r.act {
        Act::Watch { name, base } => Side {
            watched: placed.watched.insert(name, text(base)),
            merged: if w.staged.dom().contains(name) && !w.staged[name].strange {
                now_had(placed, w.staged[name], text(base))
            } else {
                placed.merged
            },
            ..placed
        },
        _ => placed,
    };
    World { mem: Side { state: claim(r.state), ..side }, ..w }
}

/// What `settle` answers.
pub open spec fn settled(b: Text, new: Text, staged: Staged, stage: Look, place: Look, quiet: bool, r: Step) -> bool {
    let (s, p) = (seen(stage), seen(place));
    let not_moved = if new is None { seen_id(place) == Some(staged.id) } else {
        seen_id(stage) == Some(staged.id)
    };
    let moved = if new is None { seen_id(stage) == Some(staged.id) } else {
        seen_id(place) == Some(staged.id) || b is Some && s == b
    };
    let watches = |place_base: Text, watched: Text| {
        &&& claim(r.state) == (Claim::Clean { base: place_base })
        &&& r.act matches Act::Watch { name, base } && name == staged.name && text(base) == watched
    };
    &&& r.merge is None
    &&& if stage is Unknown || place is Unknown {
        r.act is Wait && !r.unsure
    } else if not_moved {
        watches(b, new) && !r.unsure
    } else if moved {
        watches(new, b) && !r.unsure
    } else if !quiet || place is Strange {
        r.act is Wait && !r.unsure
    } else if (!(stage is File) || s == new || s == b) && (p == new || p == b) {
        watches(if p == new { new } else { b }, if stage is Strange { b } else if new == s { new } else { b }) && !r.unsure
    } else {
        watches(p, s) && r.unsure
    }
    &&& r.act is Wait ==> claim(r.state) == (Claim::Intent { base: b, new, staged })
}

proof fn decision_is_safe(event: Event, w: World, r: Step)
    requires
        inv(w),
        truthful(event, w),
        match (w.mem.state, event) {
            (Claim::Intent { base, new, staged }, Event::Both { stage, place, quiet }) => settled(
                base,
                new,
                staged,
                stage,
                place,
                quiet,
                r,
            ),
            (Claim::Intent { base, new, staged }, Event::Exchanged) => {
                &&& claim(r.state) == (Claim::Clean { base: new })
                &&& r.merge is None
                &&& r.act matches Act::Watch { name, base: watched } && name == staged.name && text(watched)
                    == base
            },
            (Claim::Clean { base }, Event::Staged { new, staged }) => claim(r.state) == (Claim::Intent {
                base,
                new: text(new),
                staged,
            }) && r.merge is None && !(r.act is Watch),
            (Claim::Clean { base }, Event::Place { look, quiet, .. }) => {
                &&& !(r.act is Watch)
                &&& {
                    ||| claim(r.state) == w.mem.state && r.merge is None
                    ||| {
                        &&& is_told(look) && quiet
                        &&& base != seen(look)
                        &&& claim(r.state) == (Claim::Clean { base: seen(look) })
                        &&& r.merge matches Some(m) && text(m.base) == base && text(m.outside) == seen(look)
                    }
                }
            },
            _ => claim(r.state) == w.mem.state && r.merge is None && !(r.act is Watch),
        },
    ensures
        exact(event, w, r),
        accounted(event, w, r),
        inv(decided(event, w, r)),
{
    let v = decided(event, w, r);
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) implies upto(v.mem, v.staged[n])
        < v.staged[n].texts.len() by {
        assert(w.staged.dom().contains(n));
    }
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) && !names(v.mem, n) implies done_with(
        v.mem,
        v.staged[n],
    ) by {
        assert(w.staged.dom().contains(n));
        assert(!names(w.mem, n));
    }
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) && v.mem.watched.dom().contains(n) implies
        v.staged[n].strange || had(v.mem, v.staged[n]) == v.mem.watched[n] by {
        assert(w.staged.dom().contains(n));
    }
    assert(side_ok(v.mem, v));
    assert(side_ok(v.saved, v));
}

// The other steps of the world. Each keeps the invariant, so every order of them does.

/// The start: a file the daemon has never seen, with any text.
proof fn never_seen(id: Option<u64>, now: Text)
    requires id is None <==> now is None,
    ensures
        inv(({
            let side = Side { state: Claim::Clean { base: None }, watched: Map::empty(), merged: Map::empty() };
            let place = Line {
                key: 0,
                id,
                texts: seq![None, now],
                now,
                busy: false,
                open: true,
                strange: false,
            };
            World { place, staged: Map::empty(), exchanged: Set::empty(), mem: side, saved: side, next: 1 }
        })),
{
}

/// The line after a program changed it; with `done`, `now` is what it means the file to have.
pub open spec fn changed(l: Line, id: Option<u64>, now: Text, strange: bool, done: bool) -> Line {
    Line { id, now, strange, busy: !done, texts: if done { l.texts.push(now) } else { l.texts }, ..l }
}

pub open spec fn moves(side: Side, id: Option<u64>) -> bool {
    side.state matches Claim::Intent { staged, .. } && id == Some(staged.id)
}

/// Another program takes a step of changing, creating, deleting or replacing the shared file.
/// A new file has an identity that no file had (`sandbox::look`).
proof fn outside_step(w: World, id: Option<u64>, now: Text, strange: bool, done: bool)
    requires
        inv(w),
        id is None <==> now is None,
        id is None ==> !strange,
        id is Some ==> id == w.place.id || !moves(w.mem, id) && !moves(w.saved, id),
    ensures
        inv(World { place: changed(w.place, id, now, strange, done), ..w }),
{
}

/// Another program writes through a handle to a file that the daemon took out of its place, at
/// any time later.
proof fn late_write(w: World, name: u64, now: Text, done: bool)
    requires
        inv(w),
        w.staged.dom().contains(name),
        w.staged[name].open,
        now is Some,
    ensures
        inv(({
            let l = w.staged[name];
            World { staged: w.staged.insert(name, changed(l, l.id, now, l.strange, done)), ..w }
        })),
{
}

/// The last program that had it open to write closes it.
proof fn closed(w: World, name: u64)
    requires
        inv(w),
        w.staged.dom().contains(name),
        !w.staged[name].busy,
    ensures
        inv(World { staged: w.staged.insert(name, Line { open: false, ..w.staged[name] }), ..w }),
{
}

/// The shared folder is copied or restored: every file has another identity.
proof fn renumber(w: World, place: Option<u64>, staged: Map<u64, Line>)
    requires
        inv(w),
        place is Some <==> w.place.id is Some,
        !moves(w.mem, place) && !moves(w.saved, place),
        staged.dom() == w.staged.dom(),
        forall|n: u64| #[trigger] staged.dom().contains(n) ==> {
            let id = staged[n].id;
            staged[n] == (Line { id, ..w.staged[n] }) && id is Some && !moves(w.mem, id) && !moves(w.saved, id)
        },
    ensures
        inv(World { place: Line { id: place, ..w.place }, staged, ..w }),
{
    let v = World { place: Line { id: place, ..w.place }, staged, ..w };
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) implies w.staged.dom().contains(n) by {}
    assert(side_ok(v.mem, v));
    assert(side_ok(v.saved, v));
}

/// Somebody deletes a staged file. What only it had is gone, but nothing else.
proof fn staged_deleted(w: World, name: u64)
    requires inv(w),
    ensures inv(World { staged: w.staged.remove(name), ..w }),
{
}

/// The daemon stages a file under a name that was never in use.
proof fn stage(w: World, name: u64, id: u64, new: Text) -> (v: World)
    requires
        inv(w),
        !w.staged.dom().contains(name),
        !w.exchanged.contains(name),
        !names(w.mem, name) && !names(w.saved, name),
        new is Some,
    ensures
        inv(v),
        !v.mem.merged.dom().contains(v.staged[name].key),
{
    let l = Line {
        key: w.next,
        id: Some(id),
        texts: seq![new],
        now: new,
        busy: false,
        open: false,
        strange: false,
    };
    World { staged: w.staged.insert(name, l), next: w.next + 1, ..w }
}

/// The world after the exchange: the lines change places. A file that is to be made only where
/// none is leaves nothing under the staged name; one that is to go leaves nothing in its place.
pub open spec fn after_exchange(w: World, name: u64) -> World {
    let staged = if w.place.id is Some {
        w.staged.insert(name, Line { open: true, ..w.place })
    } else {
        w.staged.remove(name)
    };
    let nothing = Line {
        key: w.next,
        id: None,
        texts: seq![None],
        now: None,
        busy: false,
        open: false,
        strange: false,
    };
    World {
        place: if w.staged.dom().contains(name) { w.staged[name] } else { nothing },
        staged,
        exchanged: w.exchanged.insert(name),
        next: w.next + 1,
        ..w
    }
}

/// `Act::Exchange`. A file that has a base is only exchanged for a file that is there.
proof fn exchange(w: World, name: u64)
    requires
        inv(w),
        w.mem == w.saved,
        w.mem.state matches Claim::Intent { base, new, staged } && staged.name == name && (new is Some
            ==> w.staged.dom().contains(name)) && (w.place.id is Some || base is None && !w.place.busy
            && w.place.texts.last() is None),
        !w.exchanged.contains(name),
    ensures
        inv(after_exchange(w, name)),
{
    let v = after_exchange(w, name);
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) && n != name implies w.staged.dom().contains(n)
        && v.staged[n] == w.staged[n] by {}
    assert(side_ok(v.mem, v));
}

/// The state and the document are saved, in one transaction.
proof fn save(w: World)
    requires inv(w),
    ensures inv(World { saved: w.mem, ..w }),
{
}

/// The process dies, at any point; the next one starts from the store.
proof fn kill(w: World)
    requires inv(w),
    ensures inv(World { mem: w.saved, ..w }),
{
}

/// The daemon deletes a staged file: allowed for a name that the store does not have (any more).
proof fn drop_loses_nothing(w: World, name: u64)
    requires
        inv(w),
        w.staged.dom().contains(name),
        !names(w.saved, name),
    ensures
        done_with(w.saved, w.staged[name]),
        inv(World { staged: w.staged.remove(name), ..w }),
{
}

/// The world after a file that is watched was looked at.
pub open spec fn watched_so(w: World, name: u64, r: Watched) -> World {
    match r {
        Watched::Changed(m) => {
            let l = w.staged[name];
            World {
                mem: Side {
                    watched: w.mem.watched.insert(name, text(m.outside)),
                    merged: w.mem.merged.insert(l.key, (l.texts.len() - 1) as nat),
                    ..w.mem
                },
                ..w
            }
        },
        Watched::Forget => World { mem: Side { watched: w.mem.watched.remove(name), ..w.mem }, ..w },
        _ => w,
    }
}

/// What a displaced file has beyond the document is merged exactly once too, however late it is
/// written; and it is forgotten only when nothing can come any more.
proof fn watch_is_exact(w: World, name: u64, base: Content, look: Look, quiet: bool, may_go: bool, r: Watched)
    requires
        inv(w),
        w.mem.watched.dom().contains(name),
        w.mem.watched[name] == text(base),
        tells_staged(look, w, name),
        w.staged.dom().contains(name) ==> (quiet ==> !w.staged[name].busy) && (may_go
            ==> !w.staged[name].open),
        call_ensures(watch, (&base, look, quiet, may_go), r),
    ensures
        inv(watched_so(w, name, r)),
        r matches Watched::Changed(m) ==> w.staged.dom().contains(name) && text(m.base) == had(
            w.mem,
            w.staged[name],
        ) && text(m.outside) == w.staged[name].texts.last() && text(m.base) != text(m.outside),
{
    let v = watched_so(w, name, r);
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) && !names(v.mem, n) implies done_with(
        v.mem,
        v.staged[n],
    ) by {
        assert(w.staged.dom().contains(n));
        if n != name {
            assert(!names(w.mem, n));
            assert(w.staged.dom().contains(name) ==> w.staged[n].key != w.staged[name].key);
            assert(done_with(w.mem, w.staged[n]));
            assert(had(v.mem, w.staged[n]) == had(w.mem, w.staged[n]));
        } else {
            assert(r is Forget);
            assert(upto(v.mem, v.staged[n]) == upto(w.mem, w.staged[n]));
            assert(tells(look, w.staged[n]));
            assert(may_go && !w.staged[n].open);
            assert(line_ok(w.staged[n], w.next));
            assert(!w.staged[n].strange ==> all_merged(w.mem, w.staged[n]));
        }
    }
    assert(side_ok(v.mem, v));
    assert(side_ok(v.saved, v));
}

/// After a kill anywhere: the state as saved, and one quiet look at each of the two names. Ends
/// with the text of the file as the base, and everything of it accounted for. The displaced file
/// is watched from then on.
proof fn recovers(saved: State, stage: Look, place: Look, first: Step, shared: Content, second: Step, w: World)
    requires
        inv(w),
        w.mem == w.saved,
        w.mem.state == claim(saved),
        !w.place.busy,
        !(stage is Unknown) && is_told(place),
        truthful(Event::Both { stage, place, quiet: true }, w),
        tells(place, w.place),
        call_ensures(step, (saved, Event::Both { stage, place, quiet: true }), first),
        call_ensures(
            step,
            (first.state, Event::Place { look: place, quiet: true, shared, joining: false }),
            second,
        ),
    ensures
        claim(second.state) == (Claim::Clean { base: w.place.texts.last() }),
        exists|v: World| #![trigger inv(v)] inv(v) && v.place == w.place && v.staged == w.staged && v.mem.state
            == claim(second.state) && all_merged(v.mem, v.place),
{
    let w1 = decided(Event::Both { stage, place, quiet: true }, w, first);
    assert(inv(w1));
    let w2 = decided(Event::Place { look: place, quiet: true, shared, joining: false }, w1, second);
    assert(inv(w2));
    assert(all_merged(w2.mem, w2.place));
}

} // verus!
