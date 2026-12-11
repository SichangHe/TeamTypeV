// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Pure core of which editor holds an OT server ("session") for which file.
//!
//! Written in the Verus subset: this very file compiles with plain `cargo` (the `verus!` macro
//! erases the specs) and is verified by `verus`; see `verification/inplace/conn.md`.
//! `Sessions<S>` is one editor's map from a file (its path bytes) to a server `S`; it carries a
//! ghost log of every open (`true`) and drop (`false`: close, invalidation, rejected edit) for this
//! editor, and its invariant is: a file has a server iff the log's last event for it is an open.
//! The daemon keeps one `Sessions` per editor; `held_by_any` is its decision over all `N` editors
//! (a held file's writes are held back; `release_files` writes and unlists files no longer held).
use vstd::prelude::*;

verus! {

/// Whether the last event for `f` in the log `h` is an open.
pub open spec fn is_open(h: Seq<(bool, Seq<u8>)>, f: Seq<u8>) -> bool
    decreases h.len(),
{
    if h.len() == 0 {
        false
    } else if h.last().1 == f {
        h.last().0
    } else {
        is_open(h.drop_last(), f)
    }
}

/// One more event only changes the state of its own file.
pub proof fn lemma_log_push(h: Seq<(bool, Seq<u8>)>, e: (bool, Seq<u8>), f: Seq<u8>)
    ensures is_open(h.push(e), f) == if e.1 == f { e.0 } else { is_open(h, f) },
{
    assert(h.push(e).drop_last() == h);
}

/// One editor's open files and their servers.
pub struct Sessions<S> {
    keys: Vec<Vec<u8>>,
    vals: Vec<S>,
    #[expect(dead_code, reason = "ghost: only specs read it")]
    hist: Ghost<Seq<(bool, Seq<u8>)>>,
}

/// The editors that hold `f`, as an `N`-editor fact.
pub open spec fn held(doms: Seq<ISet<Seq<u8>>>, f: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < doms.len() && #[trigger] doms[i].contains(f)
}

impl<S> Sessions<S> {
    /// This editor's log of opens and drops.
    pub closed spec fn log(&self) -> Seq<(bool, Seq<u8>)> {
        self.hist@
    }

    /// The files with a server.
    pub closed spec fn dom(&self) -> ISet<Seq<u8>> {
        ISet::new(|f: Seq<u8>| exists|i: int| 0 <= i < self.keys@.len() && #[trigger] self.keys@[i]@ == f)
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.keys@.len() == self.vals@.len()
        &&& forall|i: int, j: int| 0 <= i < j < self.keys@.len() ==> #[trigger] self.keys@[i]@ != #[trigger] self.keys@[j]@
        &&& forall|f: Seq<u8>| #[trigger] self.dom().contains(f) == is_open(self.log(), f)
    }

    /// The safety property: a server exists iff the editor opened the file and has not dropped
    /// it since.
    pub proof fn lemma_iff(&self, f: Seq<u8>)
        requires self.wf(),
        ensures self.dom().contains(f) == is_open(self.log(), f),
    {
    }

    pub fn new() -> (r: Self)
        ensures r.wf(), r.log() == Seq::<(bool, Seq<u8>)>::empty(), r.dom() == ISet::<Seq<u8>>::empty(),
    {
        let r = Self { keys: Vec::new(), vals: Vec::new(), hist: Ghost(Seq::empty()) };
        assert(r.dom() =~= ISet::<Seq<u8>>::empty());
        r
    }

    /// The index of `f`, if it has a server.
    fn find(&self, f: &[u8]) -> (r: Option<usize>)
        requires self.wf(),
        ensures
            r is None ==> !self.dom().contains(f@),
            r matches Some(i) ==> i < self.keys@.len() && self.keys@[i as int]@ == f@ && self.dom().contains(f@),
    {
        let mut i: usize = 0;
        while i < self.keys.len()
            invariant
                i <= self.keys@.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] self.keys@[k]@ != f@,
            decreases self.keys@.len() - i,
        {
            if same(self.keys[i].as_slice(), f) {
                assert(self.dom().contains(self.keys@[i as int]@));
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn contains(&self, f: &[u8]) -> (r: bool)
        requires self.wf(),
        ensures r == self.dom().contains(f@), r == is_open(self.log(), f@),
    {
        self.find(f).is_some()
    }

    /// Open (or reopen) `f` with a fresh server; other files are untouched.
    pub fn open(&mut self, f: Vec<u8>, s: S)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push((true, f@)),
            final(self).dom() == old(self).dom().insert(f@),
    {
        let ghost g = f@;
        if let Some(i) = self.find(f.as_slice()) {
            self.vals.set(i, s);
        } else {
            self.keys.push(f);
            self.vals.push(s);
        }
        proof {
            if !old(self).dom().contains(g) {
                assert(self.keys@.last()@ == g);
                assert forall|h: Seq<u8>| #[trigger] self.dom().contains(h) == old(self).dom().insert(g).contains(h) by {
                    if old(self).dom().contains(h) {
                        let k = choose|k: int| 0 <= k < old(self).keys@.len() && #[trigger] old(self).keys@[k]@ == h;
                        assert(self.keys@[k]@ == h);
                    }
                    if h == g {
                        assert(self.keys@[self.keys@.len() - 1]@ == h);
                    }
                }
                assert forall|a: int, b: int| 0 <= a < b < self.keys@.len() implies #[trigger] self.keys@[a]@ != #[trigger] self.keys@[b]@ by {
                    if b == self.keys@.len() - 1 && self.keys@[a]@ == g {
                        assert(old(self).keys@[a]@ == g);
                        assert(old(self).dom().contains(g));
                    }
                }
            } else {
                assert(self.dom() =~= old(self).dom());
            }
        }
        assert(self.dom() =~= old(self).dom().insert(g));
        proof { self.hist@ = self.hist@.push((true, g)); }
        assert forall|x: Seq<u8>| #[trigger] self.dom().contains(x) == is_open(self.log(), x) by {
            lemma_log_push(old(self).log(), (true, g), x);
        };
    }

    /// Drop `f`'s server (close, invalidation or a rejected edit) and return it; other files are
    /// untouched.
    pub fn drop_file(&mut self, f: &[u8]) -> (r: Option<S>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push((false, f@)),
            final(self).dom() == old(self).dom().remove(f@),
            r is Some == old(self).dom().contains(f@),
    {
        if let Some(i) = self.find(f) {
                let ghost ok = self.keys@;
                self.keys.remove(i);
                let v = self.vals.remove(i);
                proof { self.hist@ = self.hist@.push((false, f@)); }
                assert forall|h: Seq<u8>| #[trigger] self.dom().contains(h) == old(self).dom().remove(f@).contains(h) by {
                    if self.dom().contains(h) {
                        let k = choose|k: int| 0 <= k < self.keys@.len() && #[trigger] self.keys@[k]@ == h;
                        if k < i {
                            assert(ok[k]@ == h);
                        } else {
                            assert(ok[k + 1]@ == h);
                        }
                    }
                    if old(self).dom().remove(f@).contains(h) {
                        let k = choose|k: int| 0 <= k < ok.len() && #[trigger] ok[k]@ == h;
                        if k < i {
                            assert(self.keys@[k]@ == h);
                        } else {
                            assert(self.keys@[k - 1]@ == h);
                        }
                    }
                }
                assert(self.dom() =~= old(self).dom().remove(f@));
                assert forall|x: Seq<u8>| #[trigger] self.dom().contains(x) == is_open(self.log(), x) by {
                    lemma_log_push(old(self).log(), (false, f@), x);
                };
                assert forall|a: int, b: int| 0 <= a < b < self.keys@.len() implies #[trigger] self.keys@[a]@ != #[trigger] self.keys@[b]@ by {
                    let a2 = if a < i { a } else { a + 1 };
                    let b2 = if b < i { b } else { b + 1 };
                    assert(self.keys@[a] == ok[a2] && self.keys@[b] == ok[b2]);
                    assert(ok[a2]@ != ok[b2]@);
                };
                Some(v)
        } else {
                proof { self.hist@ = self.hist@.push((false, f@)); }
                assert(self.dom() =~= old(self).dom().remove(f@));
                assert forall|x: Seq<u8>| #[trigger] self.dom().contains(x) == is_open(self.log(), x) by {
                    lemma_log_push(old(self).log(), (false, f@), x);
                };
                None
        }
    }
}

/// Byte equality.
pub fn same(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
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

pub open spec fn doms_of<S>(eds: Seq<&Sessions<S>>) -> Seq<ISet<Seq<u8>>> {
    eds.map_values(|e: &Sessions<S>| e.dom())
}

/// Whether any of the `N` editors holds a server for `f` (the daemon then holds back writes).
pub fn held_by_any<S>(eds: &[&Sessions<S>], f: &[u8]) -> (r: bool)
    requires forall|i: int| 0 <= i < eds@.len() ==> (#[trigger] eds@[i]).wf(),
    ensures r == held(doms_of(eds@), f@),
{
    let mut i: usize = 0;
    while i < eds.len()
        invariant
            i <= eds@.len(),
            forall|i: int| 0 <= i < eds@.len() ==> (#[trigger] eds@[i]).wf(),
            forall|k: int| 0 <= k < i ==> !(#[trigger] eds@[k]).dom().contains(f@),
        decreases eds@.len() - i,
    {
        if eds[i].contains(f) {
            assert(doms_of(eds@)[i as int].contains(f@));
            return true;
        }
        i += 1;
    }
    assert(!held(doms_of(eds@), f@)) by {
        if held(doms_of(eds@), f@) {
            let k = choose|k: int| 0 <= k < doms_of(eds@).len() && #[trigger] doms_of(eds@)[k].contains(f@);
            assert(eds@[k].dom().contains(f@));
        }
    }
    false
}

/// `N` editors: dropping one editor's file (rejected edit, close) or the whole editor (connection
/// closed) leaves every other editor's sessions as they were, so `f` stays held iff another
/// editor still holds it.
pub proof fn lemma_drop_one(doms: Seq<ISet<Seq<u8>>>, k: int, d: ISet<Seq<u8>>, f: Seq<u8>)
    requires 0 <= k < doms.len(), !d.contains(f),
    ensures
        held(doms.update(k, d), f) == exists|j: int| 0 <= j < doms.len() && j != k && #[trigger] doms[j].contains(f),
        held(doms.remove(k), f) == exists|j: int| 0 <= j < doms.len() && j != k && #[trigger] doms[j].contains(f),
{
    let u = doms.update(k, d);
    let v = doms.remove(k);
    if held(u, f) {
        let j = choose|j: int| 0 <= j < u.len() && #[trigger] u[j].contains(f);
        assert(j != k && doms[j].contains(f));
    }
    if held(v, f) {
        let j = choose|j: int| 0 <= j < v.len() && #[trigger] v[j].contains(f);
        if j < k { assert(doms[j].contains(f)); } else { assert(doms[j + 1].contains(f)); }
    }
    if exists|j: int| 0 <= j < doms.len() && j != k && #[trigger] doms[j].contains(f) {
        let j = choose|j: int| 0 <= j < doms.len() && j != k && #[trigger] doms[j].contains(f);
        assert(u[j].contains(f));
        if j < k { assert(v[j].contains(f)); } else { assert(v[j - 1].contains(f)); }
    }
}

/// `N` editors: invalidating `f` in every editor (binary replacement) leaves nobody holding it.
pub proof fn lemma_invalidate_all(doms: Seq<ISet<Seq<u8>>>, f: Seq<u8>)
    ensures !held(doms.map_values(|d: ISet<Seq<u8>>| d.remove(f)), f),
{
}

} // verus!

impl<S> Sessions<S> {
    #[cfg(test)]
    /// The server of `f`. Trusted glue: only reads `vals`, never changes which files are held.
    pub fn get(&self, f: &[u8]) -> Option<&S> {
        self.find(f).map(|i| &self.vals[i])
    }

    /// The server of `f`, to apply an edit. Trusted glue: the borrow can change the server, not
    /// `keys`, so the invariant is kept.
    pub fn get_mut(&mut self, f: &[u8]) -> Option<&mut S> {
        self.find(f).map(|i| &mut self.vals[i])
    }
}
