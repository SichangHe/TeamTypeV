// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Pure core of the pending-write record (`DocumentActor::mark_pending` and friends) and of the
//! names under which the daemon keeps bytes it took out of a file's place (`kept_prefix`,
//! `base_marker`, `parse_kept`).
//!
//! Written in the Verus subset: this very file compiles with plain `cargo` (the `verus!` macro
//! erases the specs and the ghost field) and is verified by `verus`; see
//! `verification/inplace/README.md`. The glue in `daemon.rs` does the I/O (postcard +
//! `sandbox::replace_file`) and reports its outcome with `Pending::saved`.
//!
//! Safety properties, in English:
//! - a mark keeps an existing record's base (the oldest agreed bytes win) and adds a record for
//!   every new path, so a crash never loses what a later merge needs as its base;
//! - the document may be saved only while the record file holds exactly the in-memory record
//!   (`Pending::may_save_document`), so a crash after any document save restarts with a record
//!   for every file the saved document is ahead on;
//! - the record file only ever holds a record set the daemon had in memory at a save
//!   (`replace_file` is atomic), so the set a restart recovers is one that existed;
//! - names: decoding inverts the hex encoding exactly, so two different paths never get the same
//!   kept name and a kept name always decodes back to the path it was made for.
use std::collections::HashMap;
use std::hash::Hash;
use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

// ---------------------------------------------------------------------------------------------
// Hex names

/// The lowercase hex digit of a nibble.
pub open spec fn nib(n: u8) -> u8 {
    if n < 10 { (48 + n) as u8 } else { (87 + n) as u8 }
}

pub open spec fn is_digit(c: u8) -> bool {
    (48 <= c <= 57) || (97 <= c <= 102)
}

pub open spec fn hex_spec(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        seq![nib(s[0] / 16), nib(s[0] % 16)] + hex_spec(s.drop_first())
    }
}

pub proof fn lemma_hex_len(s: Seq<u8>)
    ensures hex_spec(s).len() == 2 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 { lemma_hex_len(s.drop_first()); }
}

pub proof fn lemma_hex_digits(s: Seq<u8>)
    ensures forall|i: int| 0 <= i < hex_spec(s).len() ==> is_digit(#[trigger] hex_spec(s)[i]),
    decreases s.len(),
{
    lemma_hex_len(s);
    if s.len() > 0 {
        lemma_hex_digits(s.drop_first());
        let h = seq![nib(s[0] / 16), nib(s[0] % 16)];
        assert forall|i: int| 0 <= i < hex_spec(s).len() implies is_digit(#[trigger] hex_spec(s)[i]) by {
            if i >= 2 { assert(hex_spec(s)[i] == hex_spec(s.drop_first())[i - 2]); }
        }
    }
}

pub proof fn lemma_hex_append(a: Seq<u8>, b: Seq<u8>)
    ensures hex_spec(a + b) == hex_spec(a) + hex_spec(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(hex_spec(a) + hex_spec(b) =~= hex_spec(b));
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_hex_append(a.drop_first(), b);
        let h = seq![nib(a[0] / 16), nib(a[0] % 16)];
        assert(h + (hex_spec(a.drop_first()) + hex_spec(b)) =~= (h + hex_spec(a.drop_first())) + hex_spec(b));
    }
}

proof fn lemma_byte_from_digits(x: u8, y: u8)
    requires nib(x / 16) == nib(y / 16), nib(x % 16) == nib(y % 16),
    ensures x == y,
{
    assert(x / 16 < 16 && y / 16 < 16);
    assert(x / 16 == y / 16);
    assert(x % 16 == y % 16);
    assert(x == 16 * (x / 16) + x % 16);
    assert(y == 16 * (y / 16) + y % 16);
}

/// Two different byte strings never have the same hex encoding.
pub proof fn lemma_hex_injective(a: Seq<u8>, b: Seq<u8>)
    requires hex_spec(a) == hex_spec(b),
    ensures a == b,
    decreases a.len(),
{
    lemma_hex_len(a);
    lemma_hex_len(b);
    if a.len() > 0 {
        assert(hex_spec(a) == seq![nib(a[0] / 16), nib(a[0] % 16)] + hex_spec(a.drop_first()));
        assert(hex_spec(b) == seq![nib(b[0] / 16), nib(b[0] % 16)] + hex_spec(b.drop_first()));
        assert(hex_spec(a)[0] == hex_spec(b)[0]);
        assert(hex_spec(a)[1] == hex_spec(b)[1]);
        lemma_byte_from_digits(a[0], b[0]);
        assert(hex_spec(a.drop_first()) =~= hex_spec(a).subrange(2, hex_spec(a).len() as int));
        assert(hex_spec(b.drop_first()) =~= hex_spec(b).subrange(2, hex_spec(b).len() as int));
        lemma_hex_injective(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

fn nib_exec(n: u8) -> (c: u8)
    requires n < 16,
    ensures c == nib(n),
{
    if n < 10 { 48 + n } else { 87 + n }
}

fn digit_exec(c: u8) -> (r: Option<u8>)
    ensures
        r is Some <==> is_digit(c),
        r matches Some(n) ==> n < 16 && nib(n) == c,
{
    match c {
        48..=57 => Some(c - 48),
        97..=102 => Some(c - 87),
        _ => None,
    }
}

/// Lowercase hex of `bytes`.
pub fn hex(bytes: &[u8]) -> (out: Vec<u8>)
    ensures out@ == hex_spec(bytes@),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            out@ == hex_spec(bytes@.subrange(0, i as int)),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        out.push(nib_exec(b / 16));
        out.push(nib_exec(b % 16));
        proof {
            let s = bytes@.subrange(0, i as int);
            assert(bytes@.subrange(0, i + 1) =~= s + seq![b]);
            lemma_hex_append(s, seq![b]);
            assert(seq![b].drop_first() =~= Seq::<u8>::empty());
            assert(hex_spec(seq![b]) == seq![nib(b / 16), nib(b % 16)] + hex_spec(seq![b].drop_first()));
            assert(hex_spec(seq![b]) =~= seq![nib(b / 16), nib(b % 16)]);
        }
        i += 1;
    }
    assert(bytes@.subrange(0, bytes.len() as int) =~= bytes@);
    out
}

/// The bytes whose `hex` is `h`; `None` if there are none (odd length or not a lowercase digit).
pub fn unhex_bytes(h: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(b) ==> hex_spec(b@) == h@,
        r is None ==> forall|b: Seq<u8>| #[trigger] hex_spec(b) != h@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i + 1 < h.len()
        invariant
            i <= h.len(),
            i % 2 == 0,
            hex_spec(out@) == h@.subrange(0, i as int),
        decreases h.len() - i,
    {
        let hi = digit_exec(h[i]);
        let lo = digit_exec(h[i + 1]);
        if let (Some(high), Some(low)) = (hi, lo) {
                assert(high * 16 <= 240) by (nonlinear_arith) requires high < 16;
                let b = high * 16 + low;
                proof {
                    assert(b / 16 == high && b % 16 == low) by (nonlinear_arith) requires high < 16, low < 16, b == high * 16 + low;
                    assert(hex_spec(seq![b]) == seq![nib(b / 16), nib(b % 16)] + hex_spec(seq![b].drop_first()));
                    let o = out@;
                    lemma_hex_append(o, seq![b]);
                    assert(seq![b].drop_first() =~= Seq::<u8>::empty());
                    assert(hex_spec(seq![b]) =~= seq![nib(b / 16), nib(b % 16)]);
                    assert(h@.subrange(0, i + 2) =~= h@.subrange(0, i as int) + seq![h[i as int], h[i + 1]]);
                }
                let ghost o = out@;
                out.push(b);
                assert(out@ =~= o + seq![b]);
                i += 2;
        } else {
                proof {
                    assert forall|b: Seq<u8>| hex_spec(b) != h@ by {
                        if hex_spec(b) == h@ {
                            lemma_hex_digits(b);
                            assert(is_digit(hex_spec(b)[i as int]));
                            assert(is_digit(hex_spec(b)[i + 1]));
                        }
                    }
                }
                return None;
        }
    }
    if i < h.len() {
        proof {
            assert forall|b: Seq<u8>| hex_spec(b) != h@ by {
                lemma_hex_len(b);
            }
        }
        return None;
    }
    assert(h@.subrange(0, i as int) =~= h@);
    Some(out)
}

/// Decoding inverts encoding: `unhex(hex(p)) == p`.
pub proof fn theorem_hex_round_trip(p: Seq<u8>, r: Option<Seq<u8>>)
    requires
        r matches Some(b) ==> hex_spec(b) == hex_spec(p),
        r is None ==> forall|b: Seq<u8>| #[trigger] hex_spec(b) != hex_spec(p),
    ensures r == Some(p),
{
    match r {
        Some(b) => lemma_hex_injective(b, p),
        None => {
            let q = p;
            assert(hex_spec(q) != hex_spec(p));
        },
    }
}

/// The name prefix under which bytes taken out of `path`'s place are kept: `kind-<hex>-`.
pub open spec fn kept_spec(kind: Seq<u8>, path: Seq<u8>) -> Seq<u8> {
    kind + seq![45u8] + hex_spec(path) + seq![45u8]
}

pub fn kept_prefix(kind: &[u8], path: &[u8]) -> (out: Vec<u8>)
    ensures out@ == kept_spec(kind@, path@),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < kind.len()
        invariant i <= kind.len(), out@ == kind@.subrange(0, i as int),
        decreases kind.len() - i,
    {
        out.push(kind[i]);
        assert(kind@.subrange(0, i + 1) =~= kind@.subrange(0, i as int).push(kind[i as int]));
        i += 1;
    }
    assert(kind@.subrange(0, kind.len() as int) =~= kind@);
    out.push(45);
    let h = hex(path);
    let mut j: usize = 0;
    let ghost start = out@;
    while j < h.len()
        invariant j <= h.len(), out@ == start + h@.subrange(0, j as int),
        decreases h.len() - j,
    {
        out.push(h[j]);
        assert(h@.subrange(0, j + 1) =~= h@.subrange(0, j as int).push(h[j as int]));
        j += 1;
    }
    assert(h@.subrange(0, h.len() as int) =~= h@);
    out.push(45);
    out
}

/// `name` without the leading `prefix`, or `None`.
pub fn strip_prefix(prefix: &[u8], name: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(rest) ==> name@ == prefix@ + rest@,
        r is None ==> forall|rest: Seq<u8>| name@ != prefix@ + rest,
{
    if name.len() < prefix.len() {
        return None;
    }
    let mut i: usize = 0;
    while i < prefix.len()
        invariant
            prefix.len() <= name.len(), i <= prefix.len(),
            forall|k: int| 0 <= k < i ==> name@[k] == prefix@[k],
        decreases prefix.len() - i,
    {
        if name[i] != prefix[i] {
            proof {
                assert forall|rest: Seq<u8>| name@ != prefix@ + rest by {
                    if name@ == prefix@ + rest { assert(name@[i as int] == (prefix@ + rest)[i as int]); }
                }
            }
            return None;
        }
        i += 1;
    }
    let mut rest: Vec<u8> = Vec::new();
    let mut j = prefix.len();
    while j < name.len()
        invariant prefix.len() <= j <= name.len(), rest@ == name@.subrange(prefix.len() as int, j as int),
        decreases name.len() - j,
    {
        rest.push(name[j]);
        assert(name@.subrange(prefix.len() as int, j + 1)
            =~= name@.subrange(prefix.len() as int, j as int).push(name[j as int]));
        j += 1;
    }
    assert(name@ =~= prefix@ + rest@);
    Some(rest)
}

/// The path bytes in a name `<prefix><hex>`: the inverse of `prefix + hex(path)`.
#[expect(clippy::question_mark, reason = "Verus takes no `?`")]
pub fn parse_hex_after(prefix: &[u8], name: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(p) ==> name@ == prefix@ + hex_spec(p@),
        r is None ==> forall|p: Seq<u8>| name@ != prefix@ + hex_spec(p),
{
    let Some(rest) = strip_prefix(prefix, name) else {
        return None;
    };
    {
        {
            let r = unhex_bytes(&rest);
            proof {
                if r is None {
                    assert forall|p: Seq<u8>| name@ != prefix@ + hex_spec(p) by {
                        if name@ == prefix@ + hex_spec(p) {
                            assert(rest@ =~= hex_spec(p)) by {
                                assert(rest@ =~= name@.subrange(prefix@.len() as int, name@.len() as int));
                                assert(hex_spec(p) =~= (prefix@ + hex_spec(p)).subrange(prefix@.len() as int, name@.len() as int));
                            }
                        }
                    }
                }
            }
            r
        }
    }
}

/// The path of a kept name `kind-<hex>-<anything>` (or `kind-<hex>`), as the daemon reads it
/// back: everything up to the first `-` after the kind is the hex.
pub fn parse_kept(kind: &[u8], name: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        forall|p: Seq<u8>, s: Seq<u8>| name@ == #[trigger] (kept_spec(kind@, p) + s) ==> (r matches Some(v) && v@ == p),
{
    let mut pre = Vec::new();
    let mut i: usize = 0;
    while i < kind.len()
        invariant i <= kind.len(), pre@ == kind@.subrange(0, i as int),
        decreases kind.len() - i,
    {
        pre.push(kind[i]);
        assert(kind@.subrange(0, i + 1) =~= kind@.subrange(0, i as int).push(kind[i as int]));
        i += 1;
    }
    pre.push(45);
    assert(pre@ =~= kind@ + seq![45u8]);
    let Some(rest) = strip_prefix(&pre, name) else {
        {
            proof {
                assert forall|p: Seq<u8>, s: Seq<u8>| name@ != #[trigger] (kept_spec(kind@, p) + s) by {
                    assert(kept_spec(kind@, p) + s =~= pre@ + (hex_spec(p) + seq![45u8] + s));
                }
            }
            return None;
        }
    };
    // The hex runs up to the first `-`.
    let mut j: usize = 0;
    while j < rest.len() && rest[j] != 45
        invariant j <= rest.len(), forall|n: int| 0 <= n < j ==> rest@[n] != 45u8,
        decreases rest.len() - j,
    {
        j += 1;
    }
    let mut digits = Vec::new();
    let mut n: usize = 0;
    while n < j
        invariant n <= j <= rest.len(), digits@ == rest@.subrange(0, n as int),
        decreases j - n,
    {
        digits.push(rest[n]);
        assert(rest@.subrange(0, n + 1) =~= rest@.subrange(0, n as int).push(rest[n as int]));
        n += 1;
    }
    let r = unhex_bytes(&digits);
    proof {
        assert forall|p: Seq<u8>, s: Seq<u8>| name@ == #[trigger] (kept_spec(kind@, p) + s) implies (r matches Some(v) && v@ == p) by {
            let hp = hex_spec(p);
            assert(kept_spec(kind@, p) + s =~= pre@ + (hp + seq![45u8] + s));
            assert(rest@ =~= hp + seq![45u8] + s) by {
                assert(rest@ =~= name@.subrange(pre@.len() as int, name@.len() as int));
                assert((pre@ + (hp + seq![45u8] + s)).subrange(pre@.len() as int, name@.len() as int)
                    =~= hp + seq![45u8] + s);
            }
            lemma_hex_digits(p);
            // the first `-` is right after the hex
            if j < hp.len() {
                assert(is_digit(hp[j as int]));
                assert(rest@[j as int] == hp[j as int]);
            }
            if j > hp.len() {
                assert(rest@[hp.len() as int] == 45u8);
            }
            assert(j == hp.len());
            assert(digits@ =~= hp);
            theorem_hex_round_trip(p, match r { Some(b) => Some(b@), None => None });
        }
    }
    r
}

/// Two different paths never get the same kept name, whatever follows the prefix.
pub proof fn theorem_kept_injective(kind: Seq<u8>, p1: Seq<u8>, s1: Seq<u8>, p2: Seq<u8>, s2: Seq<u8>)
    requires kept_spec(kind, p1) + s1 == kept_spec(kind, p2) + s2,
    ensures p1 == p2,
{
    let n = kept_spec(kind, p1) + s1;
    lemma_hex_digits(p1);
    lemma_hex_digits(p2);
    lemma_hex_len(p1);
    lemma_hex_len(p2);
    let l = kind.len() + 1int;
    let h1 = hex_spec(p1);
    let h2 = hex_spec(p2);
    // the first `-` after `kind-` ends each hex
    assert forall|k: int| 0 <= k < h1.len() implies n[l + k] == h1[k] by {}
    assert forall|k: int| 0 <= k < h2.len() implies n[l + k] == h2[k] by {
        assert(n == kept_spec(kind, p2) + s2);
    }
    assert(n[l + h1.len() as int] == 45u8);
    assert(n[l + h2.len() as int] == 45u8) by { assert(n == kept_spec(kind, p2) + s2); }
    if h1.len() < h2.len() { assert(is_digit(h2[h1.len() as int])); }
    if h2.len() < h1.len() { assert(is_digit(h1[h2.len() as int])); }
    assert(h1 =~= h2) by {
        assert forall|k: int| 0 <= k < h1.len() implies h1[k] == h2[k] by {
            assert(n[l + k] == h2[k]);
        }
    }
    lemma_hex_injective(p1, p2);
}

// ---------------------------------------------------------------------------------------------
// The pending-write record and its copy on disk

/// What a start does with the record file of an earlier run: `(apply, void)`. The records are
/// applied only to the saved document they were made for (`document_loaded`: it was read, not
/// replaced by an empty one after a failed read, and not skipped by `init`); otherwise, when
/// persisting, they are void and the next document save must overwrite them.
pub fn start_records(persist: bool, init: bool, document_loaded: bool) -> (r: (bool, bool))
    ensures
        r.0 ==> document_loaded && persist && !init,
        r.0 ==> !r.1,
        persist ==> (r.0 || r.1),
        !persist ==> !r.0 && !r.1,
{
    (document_loaded && persist && !init, persist && (init || !document_loaded))
}

/// The in-memory record (`list`), whether the file `.teamtypev/pending-writes` failed to take it
/// (`unsaved`), and, as ghost state, what that file holds (`disk`): what a restart recovers.
pub struct Pending<K, B> {
    list: HashMap<K, Option<B>>,
    unsaved: bool,
    disk: Ghost<Map<K, Option<B>>>,
}

pub open spec fn key_model<K>() -> bool {
    vstd::std_specs::hash::obeys_key_model::<K>()
}

impl<K: Eq + Hash, B> Pending<K, B> {
    pub closed spec fn view_list(&self) -> Map<K, Option<B>> {
        self.list@
    }

    /// What the file holds: what a restart recovers.
    pub closed spec fn view_disk(&self) -> Map<K, Option<B>> {
        self.disk@
    }

    pub closed spec fn view_unsaved(&self) -> bool {
        self.unsaved
    }

    /// The crash invariant: unless the last save failed, the file holds exactly the record.
    pub open spec fn inv(&self) -> bool {
        !self.view_unsaved() ==> self.view_disk() == self.view_list()
    }

    /// An empty record. `unsaved`: the file is to be (re)written by the next document save
    /// (it may hold records of an earlier run that are void).
    pub fn new(unsaved: bool) -> (r: Self)
        ensures
            r.view_list() == Map::<K, Option<B>>::empty(),
            r.view_unsaved() == unsaved,
            unsaved ==> r.inv(),
    {
        Self { list: HashMap::new(), unsaved, disk: Ghost(arbitrary()) }
    }

    /// Takes the records just read from the file.
    pub fn load(&mut self, list: HashMap<K, Option<B>>)
        ensures final(self).view_list() == list@, !final(self).view_unsaved(), final(self).inv(),
    {
        self.list = list;
        self.unsaved = false;
        self.disk = Ghost(self.list@);
    }

    pub fn list(&self) -> (r: &HashMap<K, Option<B>>)
        ensures r@ == self.view_list(),
    {
        &self.list
    }

    pub fn contains(&self, key: &K) -> (r: bool)
        requires key_model::<K>(),
        ensures r == self.view_list().contains_key(*key),
    {
        self.list.contains_key(key)
    }

    /// `mark_pending` for one path: records `base()` unless a record exists, whose base stays.
    /// Returns whether a record was added (then the file must be saved).
    #[expect(clippy::map_entry, reason = "Verus specifies `contains_key` and `insert`, not `or_insert_with`")]
    pub fn mark<F: FnOnce() -> Option<B>>(&mut self, key: K, base: F) -> (added: bool)
        requires key_model::<K>(), base.requires(()),
        ensures
            added == !old(self).view_list().contains_key(key),
            final(self).view_list().contains_key(key),
            !added ==> final(self).view_list() == old(self).view_list(),
            added ==> final(self).view_list() == old(self).view_list().insert(key, final(self).view_list()[key])
                && base.ensures((), final(self).view_list()[key]),
            final(self).view_unsaved() == old(self).view_unsaved(),
            final(self).view_disk() == old(self).view_disk(),
    {
        if self.list.contains_key(&key) {
            false
        } else {
            let b = base();
            self.list.insert(key, b);
            true
        }
    }

    /// `rebase_pending`: the record's base becomes `base` (the file must then be saved).
    pub fn rebase(&mut self, key: K, base: Option<B>)
        requires key_model::<K>(),
        ensures
            final(self).view_list() == old(self).view_list().insert(key, base),
            final(self).view_unsaved() == old(self).view_unsaved(),
            final(self).view_disk() == old(self).view_disk(),
    {
        self.list.insert(key, base);
    }

    /// `unmark_pending`: drops the record; returns whether there was one (then save).
    pub fn unmark(&mut self, key: &K) -> (removed: bool)
        requires key_model::<K>(),
        ensures
            removed == old(self).view_list().contains_key(*key),
            final(self).view_list() == old(self).view_list().remove(*key),
            final(self).view_unsaved() == old(self).view_unsaved(),
            final(self).view_disk() == old(self).view_disk(),
    {
        self.list.remove(key).is_some()
    }

    /// The glue tried to replace the file with `list()`; `ok`: it did (the replacement is
    /// atomic, so on failure the file holds what it held).
    pub fn saved(&mut self, ok: bool)
        ensures
            final(self).view_list() == old(self).view_list(),
            final(self).view_unsaved() == !ok,
            final(self).view_disk() == (if ok { old(self).view_list() } else { old(self).view_disk() }),
            old(self).inv() ==> final(self).inv(),
    {
        self.unsaved = !ok;
        if ok {
            self.disk = Ghost(self.list@);
        }
    }

    /// Whether the file is behind the record and must be written before the document is saved.
    pub fn unsaved(&self) -> (r: bool)
        ensures r == self.view_unsaved(),
    {
        self.unsaved
    }

    /// `persist` saves the document only if this holds: then a crash right after the save
    /// recovers exactly the current record.
    pub fn may_save_document(&self) -> (r: bool)
        requires self.inv(),
        ensures r ==> self.view_disk() == self.view_list(), r == !self.view_unsaved(),
    {
        !self.unsaved
    }
}

// ---------------------------------------------------------------------------------------------
// Crash consistency over any sequence of operations

/// What the daemon does to the record, each as one handler step (the actor handles one message
/// at a time): `mark_pending`, `rebase_pending` and `unmark_pending` change the list and then
/// try to save it (`ok`: the save succeeded); a mark of an already recorded path and an unmark
/// of an unrecorded one change nothing and save nothing. A crash inside such a step, after the
/// list changed and before the save, recovers the file as it was before the step, which is the
/// recovered set of the previous point.
#[expect(dead_code, reason = "spec-only: used by the crash proof, erased by cargo")]
pub enum Op<K, B> {
    Mark(K, Option<B>, bool),
    Rebase(K, Option<B>, bool),
    Unmark(K, bool),
    /// `record_unrecorded` retrying a failed save
    Retry(bool),
    /// a document save: `persist` does it only when `may_save_document` holds after the retry
    SaveDocument,
}

#[expect(dead_code, reason = "spec-only: used by the crash proof, erased by cargo")]
pub struct St<K, B> {
    pub list: Map<K, Option<B>>,
    pub unsaved: bool,
    pub disk: Map<K, Option<B>>,
    /// the records the last document save relied on (`None`: none since the start)
    pub at_doc_save: Option<Map<K, Option<B>>>,
}

pub open spec fn save<K, B>(s: St<K, B>, ok: bool) -> St<K, B> {
    if ok { St { unsaved: false, disk: s.list, ..s } } else { St { unsaved: true, ..s } }
}

/// One operation, with the effect `Pending`'s methods ensure.
pub open spec fn step<K, B>(s: St<K, B>, op: Op<K, B>) -> St<K, B> {
    match op {
        Op::Mark(k, b, ok) =>
            if s.list.contains_key(k) { s } else { save(St { list: s.list.insert(k, b), ..s }, ok) },
        Op::Rebase(k, b, ok) => save(St { list: s.list.insert(k, b), ..s }, ok),
        Op::Unmark(k, ok) => if s.list.contains_key(k) { save(St { list: s.list.remove(k), ..s }, ok) } else { s },
        Op::Retry(ok) => if s.unsaved { save(s, ok) } else { s },
        Op::SaveDocument => if s.unsaved { s } else { St { at_doc_save: Some(s.list), ..s } },
    }
}

pub open spec fn run<K, B>(s: St<K, B>, ops: Seq<Op<K, B>>) -> St<K, B>
    decreases ops.len(),
{
    if ops.len() == 0 { s } else { run(step(s, ops[0]), ops.drop_first()) }
}

#[expect(dead_code, reason = "spec-only: used by the crash proof, erased by cargo")]
pub struct Hist<K, B> {
    pub st: St<K, B>,
    /// a successful record save happened after the last document save
    pub saved_since_doc: bool,
}

pub open spec fn hstep<K, B>(h: Hist<K, B>, op: Op<K, B>) -> Hist<K, B> {
    let t = step(h.st, op);
    Hist {
        st: t,
        saved_since_doc: match op {
            Op::SaveDocument => if h.st.unsaved { h.saved_since_doc } else { false },
            _ => h.saved_since_doc || t.disk != h.st.disk,
        },
    }
}

pub open spec fn hrun<K, B>(h: Hist<K, B>, ops: Seq<Op<K, B>>) -> Hist<K, B>
    decreases ops.len(),
{
    if ops.len() == 0 { h } else { hrun(hstep(h, ops[0]), ops.drop_first()) }
}

/// What a crash at this point recovers (`disk`) is valid:
/// - if the last record save succeeded, it is exactly the in-memory record;
/// - if no record save succeeded since the last document save, it is exactly the record that
///   document save relied on: every path the saved document is ahead on has its record, with
///   the base it had then (a later failed save or in-memory change cannot have torn it).
pub open spec fn hinv<K, B>(h: Hist<K, B>) -> bool {
    &&& (!h.st.unsaved ==> h.st.disk == h.st.list)
    &&& (h.st.at_doc_save is Some && !h.saved_since_doc ==> h.st.disk == h.st.at_doc_save->Some_0)
}

pub proof fn lemma_hstep<K, B>(h: Hist<K, B>, op: Op<K, B>)
    requires hinv(h),
    ensures hinv(hstep(h, op)),
{
}

/// Crash at any point of any operation sequence from a consistent start recovers a valid set.
pub proof fn theorem_crash_any_point<K, B>(h: Hist<K, B>, ops: Seq<Op<K, B>>, n: int)
    requires hinv(h), 0 <= n <= ops.len(),
    ensures hinv(hrun(h, ops.subrange(0, n))),
    decreases n,
{
    if n > 0 {
        assert(ops.subrange(0, n).drop_first() =~= ops.drop_first().subrange(0, n - 1));
        lemma_hstep(h, ops[0]);
        theorem_crash_any_point(hstep(h, ops[0]), ops.drop_first(), n - 1);
    }
}

/// A mark never replaces an existing record's base: after marking, a path already recorded
/// keeps its base, so a later restart merges from the oldest bytes the document agreed with.
pub proof fn theorem_mark_keeps_base<K, B>(s: St<K, B>, k: K, b: Option<B>, ok: bool, j: K)
    requires s.list.contains_key(j),
    ensures step(s, Op::Mark(k, b, ok)).list[j] == s.list[j],
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The encoding before the core (`daemon.rs`), as an oracle.
    fn old_kept_prefix(kind: &str, path: &str) -> String {
        use std::fmt::Write;
        let hex = path.bytes().fold(String::new(), |mut hex, byte| {
            let _ = write!(hex, "{byte:02x}");
            hex
        });
        format!("{kind}-{hex}-")
    }

    #[test]
    fn matches_the_old_encoding_and_round_trips() {
        for path in [
            "",
            "a",
            "dir/file.txt",
            "ünï/c\u{f0}de",
            "a-b-c",
            "-",
            "x y",
        ] {
            let kept = kept_prefix(b"displaced", path.as_bytes());
            assert_eq!(kept, old_kept_prefix("displaced", path).into_bytes());
            let mut name = kept;
            name.extend_from_slice(b"3-stage");
            assert_eq!(
                parse_kept(b"displaced", &name),
                Some(path.as_bytes().to_vec())
            );
            assert_eq!(parse_kept(b"removed", &name), None);
            let hexed = hex(path.as_bytes());
            assert_eq!(unhex_bytes(&hexed), Some(path.as_bytes().to_vec()));
            let mut marker = b"base/owner/".to_vec();
            marker.extend_from_slice(&hexed);
            assert_eq!(
                parse_hex_after(b"base/owner/", &marker),
                Some(path.as_bytes().to_vec())
            );
        }
        // Only the daemon's own (lowercase) digits decode.
        for bad in ["6", "+a", "6A", "zz", "6-"] {
            assert_eq!(unhex_bytes(bad.as_bytes()), None, "{bad}");
        }
    }

    #[test]
    fn marks_keep_bases_and_saves_track_the_file() {
        let mut pending = Pending::<u8, u8>::new(false);
        assert!(pending.mark(1, || Some(10)));
        assert!(!pending.mark(1, || Some(11)));
        assert_eq!(pending.list().get(&1), Some(&Some(10)));
        pending.saved(false);
        assert!(!pending.may_save_document());
        pending.rebase(1, None);
        assert_eq!(pending.list().get(&1), Some(&None));
        pending.saved(true);
        assert!(pending.may_save_document());
        assert!(pending.unmark(&1));
        assert!(!pending.unmark(&1));
        assert!(!pending.contains(&1));
    }
}
