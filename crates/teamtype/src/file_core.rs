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
//! What is proved, for every order of the actions of the daemon, a kill, failed saves, and
//! another program (the model below the code):
//! - each outside change is merged exactly once, from the text it was made from (`exact`)
//! - whatever the daemon throws away was merged and saved before (`drop_loses_nothing`)
//! - from any kill, one look at the staged file and one at the file end in `Clean` with the text
//!   of the file as its base, and everything merged (`recovers`)
//!
//! Assumed of the caller (`files.rs`), and tested by its simulation:
//! - a look says what is there, or `Unknown`
//! - an [`Act`] runs only after the state and the document it belongs to are saved together
//! - `Event::Place::shared` and `Event::Staged::new` are the text the document has then
// Verus takes neither closures in `map_or` nor `is_empty` here.
#![expect(clippy::len_zero, clippy::option_if_let_else)]
use vstd::prelude::*;

verus! {

/// The bytes of a file; `None`: no file.
pub type Content = Option<Vec<u8>>;

/// The file under a name of the daemon's own that is exchanged with the shared file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Staged {
    pub name: u64,
    /// The inode number of the file made there; `None`: none was made, the shared file is to go.
    pub id: Option<u64>,
}

/// What is saved about one shared file. The saved document has all text up to `base`.
#[derive(Debug, PartialEq, Eq)]
pub enum State {
    /// The file was `base` when it was last looked at or written.
    Clean { base: Content },
    /// The file may have been exchanged for the staged one, which holds `new`.
    Intent { base: Content, new: Content, staged: Staged },
}

/// What a look at a name found.
#[derive(Debug, PartialEq, Eq)]
pub enum Look {
    /// Not looked, or it could not be told: Git runs, the shared directory is gone, an I/O error.
    Unknown,
    Nothing,
    File { id: u64, bytes: Vec<u8> },
    /// Something whose bytes cannot be read: a link, a directory, a file without permission.
    Strange { id: u64 },
}

#[derive(Debug, PartialEq, Eq)]
pub enum Event {
    /// A look at the name of the staged file.
    Stage(Look),
    /// A look at the shared file, while the document has `shared` for it. `joining`: a first join
    /// that has not yet received everything.
    Place { look: Look, shared: Content, joining: bool },
    /// `new` is staged, and nothing exchanged yet.
    Staged { new: Content, staged: Staged },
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
    /// Write `new` under a name of the daemon's own, then report `Event::Staged`.
    Stage { new: Content },
    /// Exchange the staged file and the shared one in one step. Its result does not matter: the
    /// next look at the staged name tells.
    Exchange,
    /// Remove what this name has; set it aside if it is `Strange`.
    Drop(u64),
    /// Move the file next to it, under a free name: it is this user's, not yet shared.
    SetAside,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Step {
    pub state: State,
    /// Taken into the document in memory at once.
    pub merge: Option<Merge>,
    pub act: Act,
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

fn unchanged(state: State) -> (r: Step)
    ensures r.state == state, r.merge is None, r.act == Act::Nothing,
{
    Step { state, merge: None, act: Act::Nothing }
}

/// The file was exchanged for `new`, and `displaced` was in its place.
fn exchanged(base: Content, new: Content, displaced: Content, name: u64) -> (r: Step)
    ensures
        claim(r.state) == (Claim::Clean { base: text(new) }),
        r.act == Act::Drop(name),
        text(base) == text(displaced) ==> r.merge is None,
        text(base) != text(displaced) ==> (r.merge matches Some(m) && text(m.base) == text(base)
            && text(m.outside) == text(displaced)),
{
    let merge = if same(&base, &displaced) {
        None
    } else {
        Some(Merge { base, outside: displaced })
    };
    Step { state: State::Clean { base: new }, merge, act: Act::Drop(name) }
}

/// The one decision about a file. Linear in the size of the contents; copies them only when
/// another program changed the file.
pub fn step(state: State, event: Event) -> (r: Step)
    ensures
        // safety, in every world in which the event is true
        forall|w: World| #![trigger inv(w)] inv(w) && w.mem.state == claim(state) && truthful(event, w)
            ==> exact(event, w, r) && inv(decided(event, w, r)),
        // what cannot be told changes nothing
        unknown(event) || (state is Clean && event is Stage) || (state is Intent && !(event is Stage))
            ==> r == (Step { state, merge: None, act: Act::Nothing }),
        // progress
        state is Intent && event is Stage && !unknown(event) ==> r.state is Clean && r.act is Drop,
        state is Clean ==> (event matches Event::Staged { new, staged } ==> r.act == Act::Exchange
            && claim(r.state) == (Claim::Intent {
            base: claim(state).base(),
            new: text(new),
            staged,
        })),
        state is Clean && !unknown(event) ==> (event matches Event::Place { look, shared, joining }
            ==> ({
            let base = claim(state).base();
            let place = seen(look);
            &&& joining && base is None && text(shared) is None ==> r.act == Act::Nothing && r.merge is None
            // a joiner's own differing file is never merged into the shared one, nor lost
            &&& r.act == Act::SetAside <==> joining && base is None && text(shared) is Some
                && place is Some && place->0.len() > 0 && place != text(shared)
            &&& r.act == Act::SetAside ==> r.merge is None && claim(r.state) == claim(state)
            // otherwise the file's text is the base afterwards, and the document gets on the disk
            &&& !joining ==> claim(r.state) == (Claim::Clean { base: place })
            &&& !joining && place == base ==> (text(shared) == base ==> r.act == Act::Nothing)
                && (text(shared) != base ==> (r.act matches Act::Stage { new } && text(new) == text(
                shared)))
        })),
        r.act is Exchange ==> event is Staged,
        r.act is Drop ==> event is Stage,
{
    let r = match state {
        State::Intent { base, new, staged } => match event {
            Event::Stage(Look::Nothing) => match staged.id {
                None => Step {
                    state: State::Clean { base },
                    merge: None,
                    act: Act::Drop(staged.name),
                },
                Some(_) => exchanged(base, new, None, staged.name),
            },
            Event::Stage(Look::File { id, bytes }) => if is(staged.id, id) {
                Step { state: State::Clean { base }, merge: None, act: Act::Drop(staged.name) }
            } else {
                exchanged(base, new, Some(bytes), staged.name)
            },
            Event::Stage(Look::Strange { id }) => Step {
                state: State::Clean { base: if is(staged.id, id) { base } else { new } },
                merge: None,
                act: Act::Drop(staged.name),
            },
            _ => unchanged(State::Intent { base, new, staged }),
        },
        State::Clean { base } => match event {
            Event::Staged { new, staged } => Step {
                state: State::Intent { base, new, staged },
                merge: None,
                act: Act::Exchange,
            },
            Event::Place { look: Look::Nothing, shared, joining } => {
                placed(base, None, shared, joining)
            },
            Event::Place { look: Look::File { id: _, bytes }, shared, joining } => {
                placed(base, Some(bytes), shared, joining)
            },
            _ => unchanged(State::Clean { base }),
        },
    };
    proof {
        assert forall|w: World| #![trigger inv(w)]
            inv(w) && w.mem.state == claim(state) && truthful(event, w) implies exact(event, w, r)
            && inv(decided(event, w, r)) by {
            decision_is_safe(state, event, w, r);
        }
    }
    r
}

fn is(a: Option<u64>, b: u64) -> (r: bool)
    ensures r == (a == Some(b)),
{
    match a {
        Some(a) => a == b,
        None => false,
    }
}

/// The file has `place`, was `base`, and the document has `shared`.
fn placed(base: Content, place: Content, shared: Content, joining: bool) -> (r: Step)
    ensures
        ({
            let (b, p, s) = (text(base), text(place), text(shared));
            let first = joining && b is None;
            if first && s is None {
                r == (Step { state: State::Clean { base }, merge: None, act: Act::Nothing })
            } else if p == b {
                &&& claim(r.state) == (Claim::Clean { base: b })
                &&& r.merge is None
                &&& s == b ==> r.act == Act::Nothing
                &&& s != b ==> (r.act matches Act::Stage { new } && text(new) == s)
            } else if first && p is Some && p->0.len() > 0 && p != s {
                r == (Step { state: State::Clean { base }, merge: None, act: Act::SetAside })
            } else {
                &&& claim(r.state) == (Claim::Clean { base: p })
                &&& r.act == Act::Nothing
                &&& r.merge matches Some(m) && text(m.base) == b && text(m.outside) == p
            }
        }),
{
    let first = joining && base.is_none();
    if first && shared.is_none() {
        return unchanged(State::Clean { base });
    }
    if same(&place, &base) {
        let act = if same(&shared, &base) { Act::Nothing } else { Act::Stage { new: shared } };
        return Step { state: State::Clean { base }, merge: None, act };
    }
    let own = match &place {
        Some(bytes) => bytes.len() > 0,
        None => false,
    };
    if first && own && !same(&place, &shared) {
        return Step { state: State::Clean { base }, merge: None, act: Act::SetAside };
    }
    let outside = copy(&place);
    Step {
        state: State::Clean { base: place },
        merge: Some(Merge { base, outside }),
        act: Act::Nothing,
    }
}

// ---------------------------------------------------------------------------------------------
// The model: one shared file, the staged ones, the daemon's memory, the store, another program.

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

/// What is in one place, and every text it had since the daemon put a text there: each one was
/// made from the one before it.
pub ghost struct Line {
    pub key: nat,
    /// The inode number, if there is a file.
    pub id: Option<u64>,
    pub texts: Seq<Text>,
    /// Its bytes cannot be read.
    pub strange: bool,
}

/// The daemon's memory, or the store: the state, and up to which of the texts of each line its
/// document has everything (a line it says nothing about: only the first, the daemon's own).
pub ghost struct Side {
    pub state: Claim,
    pub merged: Map<nat, nat>,
}

pub ghost struct World {
    pub place: Line,
    pub staged: Map<u64, Line>,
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

pub open spec fn line_ok(l: Line, next: nat) -> bool {
    &&& l.texts.len() > 0
    &&& l.key < next
    &&& l.id is None <==> l.texts.last() is None
    &&& l.id is None ==> !l.strange
}

pub open spec fn names(state: Claim, name: u64) -> bool {
    state matches Claim::Intent { staged, .. } && staged.name == name
}

pub open spec fn was_exchanged(state: Claim, w: World) -> bool {
    state matches Claim::Intent { staged, .. } && w.staged[staged.name].id != staged.id
}

/// What the state says is true, and everything else that is staged can go.
pub open spec fn side_ok(side: Side, w: World) -> bool {
    &&& forall|key: nat| #[trigger] side.merged.dom().contains(key) ==> key < w.next
    &&& upto(side, w.place) < w.place.texts.len()
    &&& forall|n: u64| #[trigger] w.staged.dom().contains(n) ==> upto(side, w.staged[n])
        < w.staged[n].texts.len()
    &&& forall|n: u64| #[trigger] w.staged.dom().contains(n) && !names(side.state, n)
        ==> w.staged[n].strange || all_merged(side, w.staged[n])
    &&& match side.state {
        Claim::Clean { base } => had(side, w.place) == base,
        Claim::Intent { base, new, staged } => {
            let s = w.staged[staged.name];
            &&& w.staged.dom().contains(staged.name)
            &&& if s.id == staged.id {
                &&& had(side, w.place) == base
                &&& s.texts == seq![new]
                &&& s.id is Some ==> w.place.id != s.id
            } else {
                &&& had(side, s) == base
                &&& had(side, w.place) == new
            }
        },
    }
}

pub open spec fn inv(w: World) -> bool {
    &&& line_ok(w.place, w.next)
    &&& forall|n: u64| #[trigger] w.staged.dom().contains(n) ==> line_ok(w.staged[n], w.next)
        && w.staged[n].key != w.place.key
    &&& forall|n: u64, m: u64| #[trigger] w.staged.dom().contains(n) && #[trigger] w.staged.dom().contains(m)
        && n != m ==> w.staged[n].key != w.staged[m].key
    &&& side_ok(w.mem, w)
    &&& side_ok(w.saved, w)
    // nothing is exchanged before the state is saved
    &&& was_exchanged(w.mem.state, w) ==> w.mem == w.saved
}

pub open spec fn seen(look: Look) -> Text {
    match look {
        Look::File { id, bytes } => Some(bytes@),
        _ => None,
    }
}

pub open spec fn unknown(event: Event) -> bool {
    match event {
        Event::Stage(look) => look is Unknown,
        Event::Place { look, .. } => look is Unknown || look is Strange,
        Event::Staged { .. } => false,
    }
}

pub open spec fn tells(look: Look, l: Line) -> bool {
    match look {
        Look::Unknown => true,
        Look::Nothing => l.id is None,
        Look::File { id, bytes } => l.id == Some(id) && l.texts.last() == Some(bytes@) && !l.strange,
        Look::Strange { id } => l.id == Some(id) && l.strange,
    }
}

/// The line that the event is about.
pub open spec fn line_of(event: Event, w: World) -> Line {
    match event {
        Event::Place { .. } => w.place,
        Event::Stage(_) => match w.mem.state {
            Claim::Intent { staged, .. } => w.staged[staged.name],
            _ => w.place,
        },
        Event::Staged { staged, .. } => w.staged[staged.name],
    }
}

/// The event says what is so in the world.
pub open spec fn truthful(event: Event, w: World) -> bool {
    match event {
        Event::Stage(look) => w.mem.state is Intent ==> tells(look, line_of(event, w)),
        Event::Place { look, .. } => tells(look, w.place),
        Event::Staged { new, staged } => {
            let s = w.staged[staged.name];
            &&& w.staged.dom().contains(staged.name)
            &&& s.id == staged.id
            &&& s.texts == seq![text(new)]
            &&& !w.mem.merged.dom().contains(s.key)
            &&& s.id is Some ==> w.place.id != s.id
        },
    }
}

/// Exactly once, from the right text: a step merges what the line has beyond the document, all of
/// it, and nothing else.
pub open spec fn exact(event: Event, w: World, r: Step) -> bool {
    let l = line_of(event, w);
    r.merge matches Some(m) ==> {
        &&& text(m.base) == had(w.mem, l)
        &&& text(m.outside) == l.texts.last()
        &&& text(m.base) != text(m.outside)
    }
}

/// The world after the step is taken in memory.
pub open spec fn decided(event: Event, w: World, r: Step) -> World {
    let l = line_of(event, w);
    let merged = if r.merge is Some {
        w.mem.merged.insert(l.key, (l.texts.len() - 1) as nat)
    } else {
        w.mem.merged
    };
    World { mem: Side { state: claim(r.state), merged }, ..w }
}

proof fn decision_is_safe(state: State, event: Event, w: World, r: Step)
    requires
        inv(w),
        w.mem.state == claim(state),
        truthful(event, w),
        match (claim(state), event) {
            (Claim::Intent { base, new, staged }, Event::Stage(look)) => if look is Unknown {
                r.state == state && r.merge is None
            } else if look is Nothing && staged.id is None || (look matches Look::File { id, .. }
                && staged.id == Some(id)) || (look matches Look::Strange { id } && staged.id == Some(id)) {
                claim(r.state) == (Claim::Clean { base }) && r.merge is None
            } else {
                &&& claim(r.state) == (Claim::Clean { base: new })
                &&& look is Strange || base == seen(look) ==> r.merge is None
                &&& !(look is Strange) && base != seen(look) ==> (r.merge matches Some(m) && text(m.base)
                    == base && text(m.outside) == seen(look))
            },
            (Claim::Clean { base }, Event::Staged { new, staged }) => claim(r.state) == (Claim::Intent {
                base,
                new: text(new),
                staged,
            }) && r.merge is None,
            (Claim::Clean { base }, Event::Place { look, .. }) => {
                ||| claim(r.state) == claim(state) && r.merge is None
                ||| {
                    &&& !unknown(event)
                    &&& base != seen(look)
                    &&& claim(r.state) == (Claim::Clean { base: seen(look) })
                    &&& r.merge matches Some(m) && text(m.base) == base && text(m.outside) == seen(look)
                }
            },
            _ => r.state == state && r.merge is None,
        },
    ensures
        exact(event, w, r),
        inv(decided(event, w, r)),
{
    let v = decided(event, w, r);
    let l = line_of(event, w);
    assert(upto(v.mem, v.place) < v.place.texts.len());
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) implies upto(v.mem, v.staged[n])
        < v.staged[n].texts.len() by {
        assert(w.staged.dom().contains(n));
    }
    assert forall|n: u64| #[trigger] v.staged.dom().contains(n) && !names(v.mem.state, n) implies
        v.staged[n].strange || all_merged(v.mem, v.staged[n]) by {
        assert(w.staged.dom().contains(n));
    }
    assert(side_ok(v.mem, v));
    assert(side_ok(v.saved, v));
}

// The other actions of the world. Each keeps the invariant, so every order of them does.

pub open spec fn append(l: Line, id: Option<u64>, now: Text, strange: bool) -> Line {
    Line { id, texts: l.texts.push(now), strange, ..l }
}

/// The start: a file the daemon has never seen, with any text.
proof fn never_seen(id: Option<u64>, now: Text)
    requires id is None <==> now is None,
    ensures
        inv(({
            let side = Side { state: Claim::Clean { base: None }, merged: Map::empty() };
            let place = Line { key: 0, id, texts: seq![None, now], strange: false };
            World { place, staged: Map::empty(), mem: side, saved: side, next: 1 }
        })),
{
}

/// Another program changes, creates, deletes or replaces the shared file. The file has the inode
/// number it had, or one that no staged file has.
proof fn outside_change(w: World, id: Option<u64>, now: Text, strange: bool)
    requires
        inv(w),
        id is None <==> now is None,
        id is None ==> !strange,
        id is Some ==> id == w.place.id || forall|n: u64| #[trigger] w.staged.dom().contains(n)
            ==> w.staged[n].id != id,
    ensures
        inv(World { place: append(w.place, id, now, strange), ..w }),
{
}

/// Another program writes through a handle it opened before the daemon exchanged the file. Not
/// after the look that settles the exchange: that write is lost (`docs/file-store.md`).
proof fn late_write(w: World, name: u64, now: Text)
    requires
        inv(w),
        names(w.mem.state, name),
        was_exchanged(w.mem.state, w),
        w.staged[name].id is Some,
        now is Some,
    ensures
        inv(World {
            staged: w.staged.insert(
                name,
                append(w.staged[name], w.staged[name].id, now, w.staged[name].strange),
            ),
            ..w
        }),
{
}

/// The daemon stages a file, or, for a removal, nothing, under a name that is not in use.
proof fn stage(w: World, name: u64, id: Option<u64>, new: Text) -> (v: World)
    requires
        inv(w),
        !w.staged.dom().contains(name),
        id is None <==> new is None,
        id is Some ==> w.place.id != id,
    ensures
        v == (World {
            staged: w.staged.insert(name, Line { key: w.next, id, texts: seq![new], strange: false }),
            next: w.next + 1,
            ..w
        }),
        inv(v),
        !v.mem.merged.dom().contains(v.staged[name].key),
{
    World {
        staged: w.staged.insert(name, Line { key: w.next, id, texts: seq![new], strange: false }),
        next: w.next + 1,
        ..w
    }
}

/// `Act::Exchange`. A removal of a file that is gone already does nothing.
proof fn exchange(w: World, name: u64)
    requires
        inv(w),
        w.mem == w.saved,
        names(w.mem.state, name),
        !was_exchanged(w.mem.state, w),
        w.staged[name].id is Some || w.place.id is Some,
    ensures
        inv(World { place: w.staged[name], staged: w.staged.insert(name, w.place), ..w }),
{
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

/// `Act::Drop`, and the removal of files that a killed process left: allowed for a name that
/// neither the state in memory nor the saved one has.
proof fn drop_loses_nothing(w: World, name: u64)
    requires
        inv(w),
        w.staged.dom().contains(name),
        !names(w.mem.state, name),
        !names(w.saved.state, name),
    ensures
        w.staged[name].strange || all_merged(w.saved, w.staged[name]),
        inv(World { staged: w.staged.remove(name), ..w }),
{
}

/// After a kill anywhere: the state as saved, one look at the staged file, one at the file.
/// Ends with the text of the file as the base, everything of it and of the displaced file merged.
#[cfg(verus_only)]
fn recovers(saved: State, stage: Look, place: Look, shared: Content, Ghost(w): Ghost<World>) -> (r: Step)
    requires
        inv(w),
        w.mem == w.saved,
        w.mem.state == claim(saved),
        truthful(Event::Stage(stage), w),
        tells(place, w.place),
        stage is Nothing || stage is File,
        place is Nothing || place is File,
    ensures
        claim(r.state) == (Claim::Clean { base: w.place.texts.last() }),
        exists|v: World| #![trigger inv(v)] inv(v) && v.place == w.place && v.staged == w.staged && v.mem.state
            == claim(r.state) && all_merged(v.mem, v.place) && forall|n: u64| #[trigger]
            v.staged.dom().contains(n) ==> v.staged[n].strange || all_merged(v.mem, v.staged[n]),
{
    let event = Event::Stage(stage);
    let ghost e1 = event;
    let first = step(saved, event);
    let ghost w1 = decided(e1, w, first);
    let event = Event::Place { look: place, shared, joining: false };
    let ghost e2 = event;
    let second = step(first.state, event);
    proof {
        let w2 = decided(e2, w1, second);
        assert(inv(w1));
        assert(inv(w2));
        assert(all_merged(w2.mem, w2.place));
    }
    second
}

} // verus!
