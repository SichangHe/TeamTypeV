// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Pure core of `OTServer`'s state transitions: revision counters, the queue of daemon
//! operations the editor has not confirmed, the last confirmed editor text and the current text.
//!
//! Written in the Verus subset: this very file compiles with plain `cargo` (the `verus!` macro
//! erases the specs) and is verified by `verus`; see `verification/inplace/check_ot.sh`.
//! The operation type is generic (`OtOp`); its `apply`/`transform` are trusted, specified by
//! uninterpreted functions `ap`/`tr_my`/`tr_their` and the TP1 axiom (`axiom_tp1`).
//! Safety properties proved here, for the real transitions:
//! - Err leaves state unchanged (`crdt_change`, `editor_base`, `editor_op` return `None` only
//!   without mutating).
//! - Revision accounting: the state invariant `wf` (queue no longer than the daemon revision and
//!   the current text equals the last confirmed text with the queue applied) holds after `new`
//!   and is preserved by every call.
//! - Every refusal is decided here, not in the glue: `crdt_change` and `editor_op` return a
//!   `Reject` (future/stale revision, overflow, op longer than its text) and change nothing.
//!   Hence `OtOp::apply`/`transform` are only ever called on ops that fit their text
//!   (`fits`, `chain_ok`: the queue is a chain of ops each fitting the text before it), which
//!   is the precondition of the TP1 axiom; the `OperationSeq` panics are unreachable if the
//!   trusted impl meets the spec.
//! - Editor and daemon agree at quiescence: `theorem_quiescent_agreement`, over every
//!   interleaving of CRDT changes, editor edits and both message deliveries, where the daemon's
//!   steps are exactly the ones these functions perform (`srv_crdt`, `srv_edit`).
#![allow(dead_code)] // ghost model types (Srv, Msg, W, ...) exist only for the proofs

use vstd::prelude::*;

verus! {

// ---------- trusted operational-transform model (ASSUMED) ----------
/// Text after applying op `o` to `d` (what `OTServer::force_apply` computes).
pub uninterp spec fn ap(d: Seq<char>, o: int) -> Seq<char>;
/// `m'` and `t'` of transforming `m` against `t` (incl. the base-length padding).
pub uninterp spec fn tr_my(m: int, t: int) -> int;
pub uninterp spec fn tr_their(m: int, t: int) -> int;

/// Whether op `o` fits text `d`: its base length is at most the length of `d` (`apply` and
/// `transform` pad a shorter op with a final retain; a longer one makes them fail).
pub uninterp spec fn fits(o: int, d: Seq<char>) -> bool;

/// TP1: `m` then `t'` equals `t` then `m'` (ASSUMED here; proved for the glue of `ot.rs` in
/// `verification/daemon_proof/ot_glue_link.rs`, see "TP1" in the DESIGN.md there), for
/// two ops that both fit `d`; and the transformed ops fit the texts they are applied to.
#[verifier::external_body]
pub proof fn axiom_tp1(d: Seq<char>, m: int, t: int)
    requires fits(m, d), fits(t, d),
    ensures
        ap(ap(d, m), tr_their(m, t)) == ap(ap(d, t), tr_my(m, t)),
        fits(tr_their(m, t), ap(d, m)),
        fits(tr_my(m, t), ap(d, t)),
{}

/// An operation; `id` names the abstract op it denotes. Implemented by `OperationSeq` in
/// `ot.rs` (trusted glue: its methods must meet these ensures).
pub trait OtOp: Sized {
    spec fn id(&self) -> int;

    /// Whether `o` fits `d` (base length at most `d`'s length).
    fn fits_in(d: &str, o: &Self) -> (r: bool)
        ensures r == fits(o.id(), d@);

    fn apply(d: &str, o: &Self) -> (r: String)
        requires fits(o.id(), d@),
        ensures r@ == ap(d@, o.id());

    /// `(m', t')` of transforming `m` (a queued daemon op) against `t` (an editor op), both
    /// meant for one text that they fit.
    fn transform(m: &Self, t: &Self) -> (r: (Self, Self))
        requires exists|d: Seq<char>| fits(m.id(), d) && fits(t.id(), d),
        ensures r.0.id() == tr_my(m.id(), t.id()), r.1.id() == tr_their(m.id(), t.id());

    fn copy(&self) -> (r: Self)
        ensures r.id() == self.id();
}

#[verifier::external_body]
fn copy_string(s: &str) -> (r: String)
    ensures r@ == s@,
{
    s.to_string()
}

#[verifier::external_body]
fn is_same_text(a: &str, b: &str) -> (r: bool)
    ensures r == (a@ == b@),
{
    a == b
}

pub open spec fn fold(d: Seq<char>, q: Seq<int>) -> Seq<char>
    decreases q.len(),
{
    if q.len() == 0 { d } else { fold(ap(d, q[0]), q.drop_first()) }
}

pub proof fn lemma_fold_snoc(d: Seq<char>, q: Seq<int>, x: int)
    ensures fold(d, q.push(x)) == ap(fold(d, q), x),
    decreases q.len(),
{
    if q.len() == 0 {
        assert(q.push(x).drop_first() =~= Seq::<int>::empty());
        assert(fold(d, q.push(x)) == fold(ap(d, x), q.push(x).drop_first()));
    } else {
        assert(q.push(x).drop_first() =~= q.drop_first().push(x));
        assert(fold(d, q.push(x)) == fold(ap(d, q[0]), q.push(x).drop_first()));
        lemma_fold_snoc(ap(d, q[0]), q.drop_first(), x);
    }
}

pub proof fn lemma_fold_split(d: Seq<char>, q: Seq<int>, k: int)
    requires 0 <= k <= q.len(),
    ensures fold(d, q) == fold(fold(d, q.subrange(0, k)), q.subrange(k, q.len() as int)),
    decreases k,
{
    if k == 0 {
        assert(q.subrange(0, 0) =~= Seq::<int>::empty());
        assert(q.subrange(0, q.len() as int) =~= q);
    } else {
        assert(q.subrange(0, k) =~= q.subrange(0, k - 1).push(q[k - 1]));
        lemma_fold_snoc(d, q.subrange(0, k - 1), q[k - 1]);
        lemma_fold_split(d, q, k - 1);
        let r = q.subrange(k - 1, q.len() as int);
        assert(r.drop_first() =~= q.subrange(k, q.len() as int));
    }
}

/// Every op of `q` fits the text it is applied to, one after the other starting from `d`.
pub open spec fn chain_ok(d: Seq<char>, q: Seq<int>) -> bool
    decreases q.len(),
{
    q.len() == 0 || (fits(q[0], d) && chain_ok(ap(d, q[0]), q.drop_first()))
}

pub proof fn lemma_chain_snoc(d: Seq<char>, q: Seq<int>, x: int)
    requires chain_ok(d, q), fits(x, fold(d, q)),
    ensures chain_ok(d, q.push(x)),
    decreases q.len(),
{
    if q.len() == 0 {
        assert(q.push(x).drop_first() =~= Seq::<int>::empty());
        assert(q.push(x)[0] == x);
        assert(fold(d, q) == d);
        assert(chain_ok(ap(d, x), Seq::<int>::empty()));
    } else {
        assert(q.push(x).drop_first() =~= q.drop_first().push(x));
        assert(q.push(x)[0] == q[0]);
        assert(fold(d, q) == fold(ap(d, q[0]), q.drop_first()));
        lemma_chain_snoc(ap(d, q[0]), q.drop_first(), x);
    }
}

/// A chain of ops splits at any point: the prefix chains from `d`, the rest from where the
/// prefix leaves off.
pub proof fn lemma_chain_split(d: Seq<char>, q: Seq<int>, k: int)
    requires chain_ok(d, q), 0 <= k <= q.len(),
    ensures
        chain_ok(d, q.subrange(0, k)),
        chain_ok(fold(d, q.subrange(0, k)), q.subrange(k, q.len() as int)),
    decreases k,
{
    if k == 0 {
        assert(q.subrange(0, 0) =~= Seq::<int>::empty());
        assert(q.subrange(0, q.len() as int) =~= q);
    } else {
        let d1 = ap(d, q[0]);
        let df = q.drop_first();
        lemma_chain_split(d1, df, k - 1);
        assert(q.subrange(0, k).drop_first() =~= df.subrange(0, k - 1));
        assert(q.subrange(0, k)[0] == q[0]);
        assert(q.subrange(k, q.len() as int) =~= df.subrange(k - 1, df.len() as int));
    }
}

/// The `i`-th op of a chain fits the text before it.
pub proof fn lemma_chain_fits(d: Seq<char>, q: Seq<int>, i: int)
    requires chain_ok(d, q), 0 <= i < q.len(),
    ensures fits(q[i], fold(d, q.subrange(0, i))),
{
    lemma_chain_split(d, q, i);
    let r = q.subrange(i, q.len() as int);
    assert(r[0] == q[i]);
}

/// `transform_through_operations` (their = o, my = q): returns (their', my').
pub open spec fn tt(o: int, q: Seq<int>) -> (int, Seq<int>)
    decreases q.len(),
{
    if q.len() == 0 {
        (o, Seq::empty())
    } else {
        let r = tt(tr_their(q[0], o), q.drop_first());
        (r.0, seq![tr_my(q[0], o)].add(r.1))
    }
}

/// Transforming `o` through a chain `q` that, like `o`, starts at `d`: the results fit too.
pub proof fn lemma_tt(d: Seq<char>, o: int, q: Seq<int>)
    requires fits(o, d), chain_ok(d, q),
    ensures
        tt(o, q).1.len() == q.len(),
        fold(ap(d, o), tt(o, q).1) == ap(fold(d, q), tt(o, q).0),
        chain_ok(ap(d, o), tt(o, q).1),
        fits(tt(o, q).0, fold(d, q)),
    decreases q.len(),
{
    if q.len() > 0 {
        let m = q[0];
        axiom_tp1(d, m, o);
        lemma_tt(ap(d, m), tr_their(m, o), q.drop_first());
        let rest = tt(tr_their(m, o), q.drop_first()).1;
        assert(seq![tr_my(m, o)].add(rest).drop_first() =~= rest);
        assert(seq![tr_my(m, o)].add(rest)[0] == tr_my(m, o));
    }
}

/// `tt` one step further: transforming through `q.push(x)`.
pub proof fn lemma_tt_snoc(o: int, q: Seq<int>, x: int)
    ensures
        tt(o, q.push(x)).0 == tr_their(x, tt(o, q).0),
        tt(o, q.push(x)).1 == tt(o, q).1.push(tr_my(x, tt(o, q).0)),
    decreases q.len(),
{
    if q.len() == 0 {
        assert(q.push(x).drop_first() =~= Seq::<int>::empty());
        assert(q.push(x)[0] == x);
        assert(tt(tr_their(x, o), Seq::<int>::empty()) == (tr_their(x, o), Seq::<int>::empty()));
        assert(seq![tr_my(x, o)].add(Seq::<int>::empty()) =~= Seq::<int>::empty().push(tr_my(x, o)));
    } else {
        assert(q.push(x).drop_first() =~= q.drop_first().push(x));
        assert(q.push(x)[0] == q[0]);
        lemma_tt_snoc(tr_their(q[0], o), q.drop_first(), x);
        let r = tt(tr_their(q[0], o), q.drop_first());
        assert(seq![tr_my(q[0], o)].add(r.1.push(tr_my(x, r.0)))
            =~= seq![tr_my(q[0], o)].add(r.1).push(tr_my(x, r.0)));
    }
}

// ---------- server state and its two transitions (the model's daemon steps) ----------
pub struct Srv {
    pub er: nat,        // editor_revision
    pub dr: nat,        // daemon_revision
    pub q: Seq<int>,    // editor_queue
    pub lc: Seq<char>,  // last confirmed editor content
    pub cur: Seq<char>, // current content
}
pub struct Msg { pub rev: nat, pub op: int, pub g: nat } // daemon -> editor; g = absolute daemon-op index (ghost)
pub struct Up { pub rev: nat, pub op: int }             // editor -> daemon
pub struct Ed { pub buf: Seq<char>, pub rd: nat, pub re: nat } // plugin's revision.daemon / revision.editor

pub open spec fn confirmed(s: Srv) -> int { s.dr - s.q.len() }
pub open spec fn swf(s: Srv) -> bool {
    s.q.len() <= s.dr && fold(s.lc, s.q) == s.cur && chain_ok(s.lc, s.q)
}

/// Messages for a queue: op i is sent with revision `rev` at absolute index g0 + i.
pub open spec fn batch(q: Seq<int>, rev: nat, g0: nat) -> Seq<Msg>
    decreases q.len(),
{
    if q.len() == 0 { Seq::empty() } else {
        seq![Msg { rev, op: q[0], g: g0 }].add(batch(q.drop_first(), rev, g0 + 1))
    }
}

/// A CRDT change `o` arrives.
pub open spec fn srv_crdt(s: Srv, o: int) -> (Srv, Msg) {
    (Srv { er: s.er, dr: s.dr + 1, q: s.q.push(o), lc: s.lc, cur: ap(s.cur, o) },
     Msg { rev: s.er, op: o, g: s.dr })
}

/// An editor edit `o` arrives, based on daemon revision `rev`.
pub open spec fn srv_edit(s: Srv, rev: nat, o: int) -> (Srv, Seq<Msg>) {
    let k = (rev - confirmed(s)) as int;
    let lc1 = fold(s.lc, s.q.subrange(0, k));
    let q1 = s.q.subrange(k, s.q.len() as int);
    let r = tt(o, q1);
    (Srv { er: s.er + 1, dr: s.dr, q: r.1, lc: ap(lc1, o), cur: ap(s.cur, r.0) },
     batch(r.1, s.er + 1, rev))
}

/// Whether op `o` alone does what the whole queue does.
pub open spec fn joins(s: Srv, o: int) -> bool {
    s.q.len() > 0 && fits(o, s.lc) && ap(s.lc, o) == s.cur
}

/// The queue replaced by the one op `o`, which counts as one revision.
pub open spec fn srv_join(s: Srv, o: int) -> Srv {
    Srv { er: s.er, dr: (confirmed(s) + 1) as nat, q: seq![o], lc: s.lc, cur: s.cur }
}

pub proof fn lemma_srv_join_wf(s: Srv, o: int)
    requires swf(s), joins(s, o),
    ensures swf(srv_join(s, o)), confirmed(srv_join(s, o)) == confirmed(s),
{
    let q = seq![o];
    assert(q.drop_first() =~= Seq::<int>::empty());
    assert(q[0] == o);
    assert(fold(ap(s.lc, o), q.drop_first()) == ap(s.lc, o));
    assert(fold(s.lc, q) == fold(ap(s.lc, o), q.drop_first()));
    assert(chain_ok(ap(s.lc, o), q.drop_first()));
}

pub proof fn lemma_srv_edit_wf(s: Srv, rev: nat, o: int)
    requires
        swf(s),
        confirmed(s) <= rev <= s.dr,
        fits(o, fold(s.lc, s.q.subrange(0, (rev - confirmed(s)) as int))),
    ensures
        swf(srv_edit(s, rev, o).0),
        fits(tt(o, s.q.subrange((rev - confirmed(s)) as int, s.q.len() as int)).0, s.cur),
{
    let k = (rev - confirmed(s)) as int;
    lemma_fold_split(s.lc, s.q, k);
    lemma_chain_split(s.lc, s.q, k);
    lemma_tt(fold(s.lc, s.q.subrange(0, k)), o, s.q.subrange(k, s.q.len() as int));
}

pub proof fn lemma_srv_crdt_wf(s: Srv, o: int)
    requires swf(s), fits(o, s.cur),
    ensures swf(srv_crdt(s, o).0),
{
    lemma_fold_snoc(s.lc, s.q, o);
    lemma_chain_snoc(s.lc, s.q, o);
}

// ---------- the executable core (called by `OTServer` in ot.rs) ----------
pub open spec fn ids<O: OtOp>(v: Seq<O>) -> Seq<int> { v.map_values(|o: O| o.id()) }

/// Why a call was refused (the state is unchanged).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reject {
    /// The editor's daemon revision is ahead of the daemon's.
    Future,
    /// The editor's daemon revision is older than what it already confirmed.
    Stale,
    /// A revision counter would overflow.
    Overflow,
    /// The op is longer than the text it is based on.
    NoFit,
}

#[derive(Debug)]
pub struct OtCore<O> {
    pub editor_revision: usize,
    pub daemon_revision: usize,
    pub editor_queue: Vec<O>,
    pub last_confirmed_editor_content: String,
    pub current_content: String,
}

impl<O: OtOp> OtCore<O> {
    pub open spec fn view(&self) -> Srv {
        Srv {
            er: self.editor_revision as nat,
            dr: self.daemon_revision as nat,
            q: ids(self.editor_queue@),
            lc: self.last_confirmed_editor_content@,
            cur: self.current_content@,
        }
    }

    pub open spec fn wf(&self) -> bool { swf(self.view()) }

    pub fn new(initial_content: String) -> (r: Self)
        ensures
            r.wf(),
            r.view() == (Srv { er: 0, dr: 0, q: Seq::empty(), lc: initial_content@, cur: initial_content@ }),
    {
        let r = Self {
            editor_revision: 0,
            daemon_revision: 0,
            editor_queue: Vec::new(),
            last_confirmed_editor_content: copy_string(&initial_content),
            current_content: initial_content,
        };
        assert(ids(r.editor_queue@) =~= Seq::<int>::empty());
        r
    }

    /// `apply_crdt_change`'s bookkeeping. Returns the editor revision to send the op with.
    /// `Err` (state unchanged) if the op does not fit the current text, or if the daemon
    /// revision would overflow.
    pub fn crdt_change(&mut self, o: O) -> (r: Result<usize, Reject>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            r is Err <==> (old(self).daemon_revision == usize::MAX
                || !fits(o.id(), old(self).current_content@)),
            r is Err ==> *final(self) == *old(self),
            r matches Err(e) ==> (e == Reject::Overflow <==> old(self).daemon_revision == usize::MAX),
            r matches Err(e) ==> (e == Reject::NoFit <==> old(self).daemon_revision != usize::MAX),
            r matches Ok(rev) ==> ({
                let (s2, m) = srv_crdt(old(self).view(), o.id());
                final(self).view() == s2 && m == (Msg { rev: rev as nat, op: o.id(), g: old(self).daemon_revision as nat })
            }),
    {
        if self.daemon_revision == usize::MAX {
            return Err(Reject::Overflow);
        }
        if !O::fits_in(&self.current_content, &o) {
            return Err(Reject::NoFit);
        }
        proof { lemma_srv_crdt_wf(self.view(), o.id()); }
        let ghost q0 = self.editor_queue@;
        self.current_content = O::apply(&self.current_content, &o);
        self.editor_queue.push(o);
        assert(ids(self.editor_queue@) =~= ids(q0).push(o.id()));
        self.daemon_revision += 1;
        Ok(self.editor_revision)
    }

    /// Validation half of `apply_editor_operation`, no mutation: the text the editor's edit
    /// (based on daemon revision `rev`) applies to, or why `rev` is impossible (from the
    /// future, older than what the editor already confirmed, or the editor revision would
    /// overflow).
    pub fn editor_base(&self, rev: usize) -> (r: Result<String, Reject>)
        requires self.wf(),
        ensures
            r is Err <==> !(confirmed(self.view()) <= rev <= self.daemon_revision
                && self.editor_revision < usize::MAX),
            r matches Err(e) ==> (e == Reject::Future <==> rev > self.daemon_revision),
            r matches Err(e) ==> (e == Reject::Stale <==> rev <= self.daemon_revision
                && rev < confirmed(self.view())),
            r matches Err(e) ==> (e == Reject::Overflow <==> confirmed(self.view()) <= rev
                <= self.daemon_revision && self.editor_revision == usize::MAX),
            r matches Ok(d) ==> d@ == fold(self.view().lc,
                self.view().q.subrange(0, rev - confirmed(self.view()))),
    {
        if rev > self.daemon_revision {
            return Err(Reject::Future); // "Editor has seen a daemon revision from the future."
        }
        let to_transform = self.daemon_revision - rev;
        if self.editor_queue.len() < to_transform {
            return Err(Reject::Stale); // "We don't have enough operations cached. Was this already processed?"
        }
        if self.editor_revision == usize::MAX {
            return Err(Reject::Overflow);
        }
        let seen = self.editor_queue.len() - to_transform;
        let mut d = copy_string(&self.last_confirmed_editor_content);
        let mut i: usize = 0;
        while i < seen
            invariant
                self.wf(),
                seen <= self.editor_queue@.len(),
                i <= seen,
                d@ == fold(self.view().lc, self.view().q.subrange(0, i as int)),
            decreases seen - i,
        {
            proof {
                let q = self.view().q;
                assert(q.subrange(0, i + 1) =~= q.subrange(0, i as int).push(q[i as int]));
                lemma_fold_snoc(self.view().lc, q.subrange(0, i as int), q[i as int]);
                lemma_chain_fits(self.view().lc, q, i as int);
            }
            d = O::apply(&d, &self.editor_queue[i]);
            i += 1;
        }
        Ok(d)
    }

    /// Mutation half of `apply_editor_operation`: confirms the ops the editor saw, transforms
    /// the editor's op `o` through the rest, and returns the transformed op for the CRDT.
    /// `Err` (state unchanged) exactly when `editor_base(rev)` is `Err` or `o` does not fit
    /// the text it is based on.
    #[expect(clippy::question_mark, reason = "Verus subset: no `?`")]
    pub fn editor_op(&mut self, rev: usize, o: &O) -> (r: Result<O, Reject>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            r is Err <==> !(confirmed(old(self).view()) <= rev <= old(self).daemon_revision
                && old(self).editor_revision < usize::MAX
                && fits(o.id(), fold(old(self).view().lc,
                    old(self).view().q.subrange(0, rev - confirmed(old(self).view()))))),
            r is Err ==> *final(self) == *old(self),
            r matches Err(e) ==> (e == Reject::Future <==> rev > old(self).daemon_revision),
            r matches Err(e) ==> (e == Reject::Stale <==> rev <= old(self).daemon_revision
                && rev < confirmed(old(self).view())),
            r matches Err(e) ==> (e == Reject::Overflow <==> confirmed(old(self).view()) <= rev
                <= old(self).daemon_revision && old(self).editor_revision == usize::MAX),
            r matches Ok(t) ==> ({
                let s = old(self).view();
                let k = (rev - confirmed(s)) as int;
                final(self).view() == srv_edit(s, rev as nat, o.id()).0
                    && t.id() == tt(o.id(), s.q.subrange(k, s.q.len() as int)).0
            }),
    {
        let base = match self.editor_base(rev) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        if !O::fits_in(&base, o) {
            return Err(Reject::NoFit);
        }
        let ghost s = self.view();
        let seen = self.editor_queue.len() - (self.daemon_revision - rev);
        let ghost q1 = s.q.subrange(seen as int, s.q.len() as int);
        proof {
            lemma_chain_split(s.lc, s.q, seen as int);
            lemma_fold_split(s.lc, s.q, seen as int);
        }
        let ghost lc1 = base@;
        let lc = O::apply(&base, o);
        let mut their = o.copy();
        let mut mine: Vec<O> = Vec::new();
        let mut i = seen;
        while i < self.editor_queue.len()
            invariant
                seen <= i <= self.editor_queue@.len(),
                s == self.view(),
                swf(s),
                lc1 == fold(s.lc, s.q.subrange(0, seen as int)),
                chain_ok(lc1, q1),
                fits(o.id(), lc1),
                q1 == s.q.subrange(seen as int, s.q.len() as int),
                their.id() == tt(o.id(), q1.subrange(0, i - seen)).0,
                ids(mine@) == tt(o.id(), q1.subrange(0, i - seen)).1,
            decreases self.editor_queue@.len() - i,
        {
            proof {
                let j = (i - seen) as int;
                assert(q1.subrange(0, j + 1) =~= q1.subrange(0, j).push(s.q[i as int]));
                lemma_tt_snoc(o.id(), q1.subrange(0, j), s.q[i as int]);
                lemma_chain_split(lc1, q1, j);
                lemma_tt(lc1, o.id(), q1.subrange(0, j));
                lemma_chain_fits(lc1, q1, j);
                assert(q1[j] == s.q[i as int]);
                let d = fold(lc1, q1.subrange(0, j));
                assert(fits(self.editor_queue@[i as int].id(), d) && fits(their.id(), d));
            }
            let ghost mine0 = mine@;
            let (m2, t2) = O::transform(&self.editor_queue[i], &their);
            mine.push(m2);
            assert(ids(mine@) =~= ids(mine0).push(tr_my(s.q[i as int], their.id())));
            their = t2;
            i += 1;
        }
        assert(q1.subrange(0, q1.len() as int) =~= q1);
        proof {
            lemma_srv_edit_wf(s, rev as nat, o.id());
            lemma_tt(lc1, o.id(), q1);
        }
        self.current_content = O::apply(&self.current_content, &their);
        self.editor_queue = mine;
        self.last_confirmed_editor_content = lc;
        self.editor_revision += 1;
        Ok(their)
    }

    /// Replaces the queue by `joined` if that does the same; else changes nothing. Only right after
    /// `editor_op`, before the queue is sent: the editor ignores all that it was sent before, so it
    /// cannot have counted any op of this queue.
    #[expect(clippy::len_zero, clippy::vec_init_then_push, reason = "Verus subset")]
    pub fn join_queue(&mut self, joined: O) -> (r: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            r <==> joins(old(self).view(), joined.id()),
            !r ==> *final(self) == *old(self),
            r ==> final(self).view() == srv_join(old(self).view(), joined.id()),
    {
        if self.editor_queue.len() == 0 || !O::fits_in(&self.last_confirmed_editor_content, &joined) {
            return false;
        }
        let text = O::apply(&self.last_confirmed_editor_content, &joined);
        if !is_same_text(&text, &self.current_content) {
            return false;
        }
        proof { lemma_srv_join_wf(self.view(), joined.id()); }
        let ghost o = joined.id();
        self.daemon_revision = self.daemon_revision - self.editor_queue.len() + 1;
        let mut queue: Vec<O> = Vec::new();
        queue.push(joined);
        self.editor_queue = queue;
        assert(ids(self.editor_queue@) =~= seq![o]);
        true
    }

    /// For `deltas_for_editor`: the text each queued op applies to, in order
    /// (`r[i]` = last confirmed text with `q[..i]` applied), and the op fits it.
    pub fn queue_bases(&self) -> (r: Vec<String>)
        requires self.wf(),
        ensures
            r@.len() == self.editor_queue@.len(),
            forall|i: int| 0 <= i < r@.len() ==>
                (#[trigger] r@[i])@ == fold(self.view().lc, self.view().q.subrange(0, i)),
            forall|i: int| 0 <= i < r@.len() ==> fits(self.view().q[i], (#[trigger] r@[i])@),
    {
        let mut r: Vec<String> = Vec::new();
        let mut d = copy_string(&self.last_confirmed_editor_content);
        let mut i: usize = 0;
        while i < self.editor_queue.len()
            invariant
                self.wf(),
                i <= self.editor_queue@.len(),
                r@.len() == i,
                d@ == fold(self.view().lc, self.view().q.subrange(0, i as int)),
                forall|j: int| 0 <= j < i ==>
                    (#[trigger] r@[j])@ == fold(self.view().lc, self.view().q.subrange(0, j)),
                forall|j: int| 0 <= j < i ==> fits(self.view().q[j], (#[trigger] r@[j])@),
            decreases self.editor_queue@.len() - i,
        {
            proof {
                let q = self.view().q;
                assert(q.subrange(0, i + 1) =~= q.subrange(0, i as int).push(q[i as int]));
                lemma_fold_snoc(self.view().lc, q.subrange(0, i as int), q[i as int]);
                lemma_chain_fits(self.view().lc, q, i as int);
            }
            r.push(copy_string(&d));
            d = O::apply(&d, &self.editor_queue[i]);
            i += 1;
        }
        r
    }
}

// ---------- the protocol world (editor + daemon + two FIFO channels) ----------
// Ported from verification/concurrency/teamtype_concurrency.rs; the daemon steps are now the
// specs `OtCore::crdt_change` / `OtCore::editor_op` are proved to implement.
pub struct W { pub srv: Srv, pub ed: Ed, pub up: Seq<Up>, pub down: Seq<Msg> }

pub open spec fn up_ops(up: Seq<Up>) -> Seq<int> { up.map_values(|u: Up| u.op) }

/// Non-stale messages (rev == er) still in flight cover absolute indices [from, to) in order.
pub open spec fn covers(down: Seq<Msg>, er: nat, from: nat, to: nat) -> bool
    decreases down.len(),
{
    if down.len() == 0 { from == to } else {
        let m = down[0];
        if m.rev == er { m.g == from && from < to && covers(down.drop_first(), er, from + 1, to) }
        else { covers(down.drop_first(), er, from, to) }
    }
}

pub open spec fn inv(w: W) -> bool {
    let s = w.srv; let e = w.ed;
    let c = confirmed(s);
    &&& swf(s)
    &&& s.er <= e.re
    &&& w.up.len() == e.re - s.er
    &&& c <= e.rd <= s.dr
    &&& forall|i: int| 0 <= i < w.up.len() ==> (#[trigger] w.up[i]).rev == e.rd
    &&& e.buf == fold(fold(s.lc, s.q.subrange(0, e.rd - c)), up_ops(w.up))
    &&& chain_ok(fold(s.lc, s.q.subrange(0, e.rd - c)), up_ops(w.up))
    &&& forall|i: int| 0 <= i < w.down.len() ==> (#[trigger] w.down[i]).rev <= s.er
    &&& forall|i: int| 0 <= i < w.down.len() && (#[trigger] w.down[i]).rev == s.er ==>
            c <= w.down[i].g < s.dr && w.down[i].op == s.q[w.down[i].g - c]
    &&& (w.up.len() == 0 ==> covers(w.down, s.er, e.rd, s.dr))
}

pub open spec fn crdt_step(w: W, o: int) -> W {
    let r = srv_crdt(w.srv, o);
    W { srv: r.0, ed: w.ed, up: w.up, down: w.down.push(r.1) }
}
pub open spec fn ed_local(w: W, o: int) -> W {
    W { srv: w.srv,
        ed: Ed { buf: ap(w.ed.buf, o), rd: w.ed.rd, re: w.ed.re + 1 },
        up: w.up.push(Up { rev: w.ed.rd, op: o }), down: w.down }
}
/// The daemon takes the editor's edit in and sends its queue: as it is, or joined into `joined`.
pub open spec fn srv_recv(w: W, joined: Option<int>) -> W {
    let u = w.up[0];
    let edited = srv_edit(w.srv, u.rev, u.op).0;
    let s = match joined { Some(o) => srv_join(edited, o), None => edited };
    W { srv: s, ed: w.ed, up: w.up.drop_first(), down: w.down.add(batch(s.q, s.er, u.rev)) }
}
/// The editor applies a daemon message iff its revision equals the editor's edit count
/// (as `vscode-plugin/src/extension.ts` does), else ignores it.
pub open spec fn ed_recv(w: W) -> W {
    let m = w.down[0];
    if m.rev == w.ed.re {
        W { srv: w.srv, ed: Ed { buf: ap(w.ed.buf, m.op), rd: w.ed.rd + 1, re: w.ed.re },
            up: w.up, down: w.down.drop_first() }
    } else {
        W { srv: w.srv, ed: w.ed, up: w.up, down: w.down.drop_first() }
    }
}

pub proof fn lemma_batch(q: Seq<int>, rev: nat, g0: nat)
    ensures
        batch(q, rev, g0).len() == q.len(),
        forall|i: int| 0 <= i < q.len() ==> (#[trigger] batch(q, rev, g0)[i]) == (Msg { rev, op: q[i], g: (g0 + i) as nat }),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_batch(q.drop_first(), rev, g0 + 1);
        let b = batch(q, rev, g0);
        let rest = batch(q.drop_first(), rev, g0 + 1);
        assert forall|i: int| 0 <= i < q.len() implies #[trigger] b[i] == (Msg { rev, op: q[i], g: (g0 + i) as nat }) by {
            if i > 0 {
                assert(b[i] == rest[i - 1]);
                assert(q.drop_first()[i - 1] == q[i]);
            }
        }
    }
}

pub proof fn lemma_covers_batch(q: Seq<int>, rev: nat, g0: nat)
    ensures covers(batch(q, rev, g0), rev, g0, g0 + q.len()),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_covers_batch(q.drop_first(), rev, g0 + 1);
        let b = batch(q, rev, g0);
        assert(b.drop_first() =~= batch(q.drop_first(), rev, g0 + 1));
    }
}

pub proof fn lemma_covers_stale_prefix(d1: Seq<Msg>, d2: Seq<Msg>, er: nat, from: nat, to: nat)
    requires forall|i: int| 0 <= i < d1.len() ==> (#[trigger] d1[i]).rev != er,
    ensures covers(d1.add(d2), er, from, to) == covers(d2, er, from, to),
    decreases d1.len(),
{
    if d1.len() == 0 {
        assert(d1.add(d2) =~= d2);
    } else {
        assert(d1.add(d2).drop_first() =~= d1.drop_first().add(d2));
        assert(d1[0].rev != er);
        assert forall|i: int| 0 <= i < d1.drop_first().len() implies (#[trigger] d1.drop_first()[i]).rev != er by {
            assert(d1.drop_first()[i] == d1[i + 1]);
        }
        lemma_covers_stale_prefix(d1.drop_first(), d2, er, from, to);
    }
}

pub proof fn lemma_covers_push(down: Seq<Msg>, er: nat, from: nat, to: nat, m: Msg)
    requires covers(down, er, from, to), m.rev == er, m.g == to,
    ensures covers(down.push(m), er, from, to + 1),
    decreases down.len(),
{
    if down.len() == 0 {
        assert(down.push(m).drop_first() =~= Seq::<Msg>::empty());
        assert(down.push(m)[0] == m);
        assert(covers(Seq::<Msg>::empty(), er, from + 1, to + 1));
    } else {
        assert(down.push(m).drop_first() =~= down.drop_first().push(m));
        assert(down.push(m)[0] == down[0]);
        if down[0].rev == er {
            lemma_covers_push(down.drop_first(), er, from + 1, to, m);
        } else {
            lemma_covers_push(down.drop_first(), er, from, to, m);
        }
    }
}

pub proof fn lemma_crdt_step(w: W, o: int)
    requires inv(w), fits(o, w.srv.cur),
    ensures inv(crdt_step(w, o)),
{
    let s = w.srv; let e = w.ed; let c = confirmed(s);
    let w2 = crdt_step(w, o);
    let s2 = w2.srv;
    lemma_srv_crdt_wf(s, o);
    assert(confirmed(s2) == c);
    assert(s.q.push(o).subrange(0, e.rd - c) =~= s.q.subrange(0, e.rd - c));
    assert forall|i: int| 0 <= i < w2.down.len() && (#[trigger] w2.down[i]).rev == s2.er
        implies c <= w2.down[i].g < s2.dr && w2.down[i].op == s2.q[w2.down[i].g - c] by {
        if i < w.down.len() {
            assert(w2.down[i] == w.down[i]);
            assert(s2.q[w.down[i].g - c] == s.q[w.down[i].g - c]);
        } else {
            assert(w2.down[i] == Msg { rev: s.er, op: o, g: s.dr });
            assert(s2.q[s.dr - c] == o);
        }
    }
    assert forall|i: int| 0 <= i < w2.down.len() implies (#[trigger] w2.down[i]).rev <= s2.er by {
        if i < w.down.len() { assert(w2.down[i] == w.down[i]); }
    }
    if w.up.len() == 0 {
        lemma_covers_push(w.down, s.er, e.rd, s.dr, Msg { rev: s.er, op: o, g: s.dr });
    }
}

pub proof fn lemma_ed_local(w: W, o: int)
    requires inv(w), fits(o, w.ed.buf),
    ensures inv(ed_local(w, o)),
{
    let w2 = ed_local(w, o);
    let s = w.srv; let e = w.ed; let c = confirmed(s);
    assert(up_ops(w2.up) =~= up_ops(w.up).push(o));
    lemma_fold_snoc(fold(s.lc, s.q.subrange(0, e.rd - c)), up_ops(w.up), o);
    lemma_chain_snoc(fold(s.lc, s.q.subrange(0, e.rd - c)), up_ops(w.up), o);
    assert forall|i: int| 0 <= i < w2.up.len() implies (#[trigger] w2.up[i]).rev == e.rd by {
        if i < w.up.len() { assert(w2.up[i] == w.up[i]); }
    }
}

pub proof fn lemma_srv_recv(w: W, joined: Option<int>)
    requires
        inv(w),
        w.up.len() > 0,
        joined matches Some(o) ==> joins(srv_edit(w.srv, w.up[0].rev, w.up[0].op).0, o),
    ensures inv(srv_recv(w, joined)),
{
    let s = w.srv; let e = w.ed; let c = confirmed(s);
    let u = w.up[0];
    assert(u.rev == e.rd);
    let edited = srv_edit(s, u.rev, u.op).0;
    let w2 = srv_recv(w, joined);
    let s2 = w2.srv;
    let k = (e.rd - c) as int;
    let lc1 = fold(s.lc, s.q.subrange(0, k));
    let q1 = s.q.subrange(k, s.q.len() as int);
    assert(up_ops(w.up)[0] == u.op);
    lemma_srv_edit_wf(s, u.rev, u.op);
    lemma_chain_split(s.lc, s.q, k);
    lemma_tt(lc1, u.op, q1);
    assert(edited.q == tt(u.op, q1).1);
    if let Some(o) = joined { lemma_srv_join_wf(edited, o); }
    let q2 = s2.q;
    assert(confirmed(s2) == e.rd);
    assert(q2.subrange(0, 0) =~= Seq::<int>::empty());
    let ops = up_ops(w.up);
    assert(ops[0] == u.op);
    assert(up_ops(w2.up) =~= ops.drop_first());
    assert(fold(lc1, ops) == fold(ap(lc1, u.op), ops.drop_first()));
    lemma_batch(q2, s.er + 1, u.rev);
    assert forall|i: int| 0 <= i < w2.down.len() implies (#[trigger] w2.down[i]).rev <= s2.er by {
        if i < w.down.len() { assert(w2.down[i] == w.down[i]); }
        else { assert(w2.down[i] == batch(q2, s.er + 1, u.rev)[i - w.down.len()]); }
    }
    assert forall|i: int| 0 <= i < w2.down.len() && (#[trigger] w2.down[i]).rev == s2.er
        implies confirmed(s2) <= w2.down[i].g < s2.dr && w2.down[i].op == s2.q[w2.down[i].g - confirmed(s2)] by {
        if i < w.down.len() {
            assert(w2.down[i] == w.down[i]);
            assert(w.down[i].rev <= s.er);
        } else {
            let j = i - w.down.len();
            assert(w2.down[i] == batch(q2, s.er + 1, u.rev)[j]);
        }
    }
    assert forall|i: int| 0 <= i < w2.up.len() implies (#[trigger] w2.up[i]).rev == e.rd by {
        assert(w2.up[i] == w.up[i + 1]);
    }
    if w2.up.len() == 0 {
        lemma_covers_batch(q2, s.er + 1, u.rev);
        assert forall|i: int| 0 <= i < w.down.len() implies (#[trigger] w.down[i]).rev != s2.er by {}
        lemma_covers_stale_prefix(w.down, batch(q2, s.er + 1, u.rev), s2.er, e.rd, s2.dr);
    }
}

pub proof fn lemma_ed_recv(w: W)
    requires inv(w), w.down.len() > 0,
    ensures inv(ed_recv(w)),
{
    let s = w.srv; let e = w.ed; let c = confirmed(s);
    let m = w.down[0];
    let w2 = ed_recv(w);
    assert(m.rev <= s.er);
    assert forall|i: int| 0 <= i < w2.down.len() implies (#[trigger] w2.down[i]).rev <= s.er by {
        assert(w2.down[i] == w.down[i + 1]);
    }
    assert forall|i: int| 0 <= i < w2.down.len() && (#[trigger] w2.down[i]).rev == s.er
        implies c <= w2.down[i].g < s.dr && w2.down[i].op == s.q[w2.down[i].g - c] by {
        assert(w2.down[i] == w.down[i + 1]);
    }
    if m.rev == e.re {
        assert(s.er == e.re);
        assert(w.up.len() == 0);
        assert(m.g == e.rd && e.rd < s.dr);
        let k = (e.rd - c) as int;
        assert(s.q.subrange(0, k + 1) =~= s.q.subrange(0, k).push(s.q[k]));
        lemma_fold_snoc(s.lc, s.q.subrange(0, k), s.q[k]);
        assert(up_ops(w.up) =~= Seq::<int>::empty());
    } else {
        if w.up.len() == 0 {
            assert(s.er == e.re);
        }
    }
}

/// The initial state after `Open` (`OtCore::new(content)`, editor buffer == content).
pub proof fn lemma_init(content: Seq<char>)
    ensures inv(W {
        srv: Srv { er: 0, dr: 0, q: Seq::empty(), lc: content, cur: content },
        ed: Ed { buf: content, rd: 0, re: 0 }, up: Seq::empty(), down: Seq::empty() }),
{
    assert(Seq::<int>::empty().subrange(0, 0) =~= Seq::<int>::empty());
    assert(up_ops(Seq::<Up>::empty()) =~= Seq::<int>::empty());
}

/// Editor and daemon agree at quiescence: nothing in flight ==> same text, all ops applied.
pub proof fn theorem_quiescent_agreement(w: W)
    requires inv(w), w.up.len() == 0, w.down.len() == 0,
    ensures w.ed.buf == w.srv.cur, w.ed.rd == w.srv.dr,
{
    let s = w.srv;
    assert(s.q.subrange(0, w.ed.rd - confirmed(s)) =~= s.q);
    assert(up_ops(w.up) =~= Seq::<int>::empty());
}

/// The real calls drive the world: a successful `crdt_change`, or `editor_op` and `join_queue`, on
/// the server in `w` yields exactly `crdt_step`/`srv_recv`, so `inv` (and hence quiescent agreement)
/// holds for every run made of real daemon calls and modeled editor steps.
pub proof fn theorem_real_steps_preserve_inv<O: OtOp>(w: W, before: OtCore<O>, after: OtCore<O>, o: O, rev: nat, joined: Option<int>, crdt: bool)
    requires
        inv(w),
        w.srv == before.view(),
        crdt ==> fits(o.id(), before.view().cur)
            && after.view() == srv_crdt(before.view(), o.id()).0,
        !crdt ==> w.up.len() > 0 && rev == w.up[0].rev && o.id() == w.up[0].op && ({
            let edited = srv_edit(before.view(), rev, o.id()).0;
            match joined {
                Some(j) => joins(edited, j) && after.view() == srv_join(edited, j),
                None => after.view() == edited,
            }
        }),
    ensures
        crdt ==> inv(crdt_step(w, o.id())) && crdt_step(w, o.id()).srv == after.view(),
        !crdt ==> inv(srv_recv(w, joined)) && srv_recv(w, joined).srv == after.view(),
{
    if crdt { lemma_crdt_step(w, o.id()); } else { lemma_srv_recv(w, joined); }
}

} // verus!
