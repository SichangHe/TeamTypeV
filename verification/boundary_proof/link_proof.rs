mod am {
// Patch fidelity: TeamTypeV's cache fold (document.rs receive_sync_message_log_patches,
// replaced_text_objects_as_puts, types.rs PatchEffect::from_patch) and the daemon's editor
// delta list (daemon.rs ReceiveSyncMessage) end at the Automerge doc's text, per key,
// given the Automerge patch contract `am_contract` (trusted; see PATCH_DESIGN.md).
use vstd::prelude::*;

verus! {

pub enum Val { Text(nat, Seq<char>), Bytes(Seq<u8>), Absent }
pub enum Edit { Splice(nat, Seq<char>), Del(nat, nat) }
pub enum Act { PutText(nat), PutBytes(Seq<u8>), PutOther, DelMap, Conflict, Ed(Edit) }
pub struct P { pub key: int, pub act: Act }
pub enum Cache { Str(Seq<char>), Bytes(Seq<u8>), Missing }

// TextDelta [retain i, insert v] / [retain i, delete n] applied by TextDelta::apply_to
// (code points; Automerge 0.10 default TextEncoding::UnicodeCodePoint). None = Err (panic).
pub open spec fn apply(s: Seq<char>, e: Edit) -> Option<Seq<char>> {
    match e {
        Edit::Splice(i, v) => if i <= s.len() {
            Some(s.subrange(0, i as int) + v + s.subrange(i as int, s.len() as int)) } else { None },
        Edit::Del(i, n) => if i + n <= s.len() {
            Some(s.subrange(0, i as int) + s.subrange((i + n) as int, s.len() as int)) } else { None },
    }
}

pub open spec fn fold(s: Seq<char>, es: Seq<Edit>) -> Option<Seq<char>> decreases es.len() {
    if es.len() == 0 { Some(s) } else {
        match fold(s, es.drop_last()) { Some(t) => apply(t, es.last()), None => None }
    }
}

pub open spec fn is_map(a: Act) -> bool { !(a is Ed) }

// Edits for key k, in order.
pub open spec fn edits_of(ps: Seq<P>, k: int) -> Seq<Edit> decreases ps.len() {
    if ps.len() == 0 { seq![] } else {
        let r = edits_of(ps.drop_last(), k);
        match ps.last().act { Act::Ed(e) => if ps.last().key == k { r.push(e) } else { r }, _ => r }
    }
}

// replaced_text_objects_as_puts: Conflict whose visible text object changed -> PutText.
// before(k) is Text(w, _) iff k is in visible_text_objects (cache == doc before).
pub open spec fn convert(p: P, before: spec_fn(int) -> Val, after: spec_fn(int) -> Val) -> P {
    if p.act is Conflict && after(p.key) is Text && before(p.key) is Text
        && before(p.key)->Text_0 != after(p.key)->Text_0 {
        P { key: p.key, act: Act::PutText(after(p.key)->Text_0) }
    } else { p }
}

// One cache update (PatchEffect::from_patch then the match in receive_sync_message_log_patches),
// projected to key k. PutText/DelMap/PutOther -> FileRemoval; FileRemoval inserts "" iff the
// file is a text object in the (final) doc, else removes; Conflict -> NoEffect.
pub open spec fn step(c: Cache, p: P, k: int, after: spec_fn(int) -> Val) -> Option<Cache> {
    if p.key != k { Some(c) } else {
        match p.act {
            Act::PutText(_) | Act::PutOther | Act::DelMap =>
                Some(if after(k) is Text { Cache::Str(seq![]) } else { Cache::Missing }),
            Act::PutBytes(b) => Some(Cache::Bytes(b)),
            Act::Conflict => Some(c),
            Act::Ed(e) => {
                let old = match c { Cache::Str(s) => s, _ => seq![] };
                match apply(old, e) { Some(t) => Some(Cache::Str(t)), None => None }
            }
        }
    }
}

pub open spec fn cfold(c: Cache, ps: Seq<P>, k: int, before: spec_fn(int) -> Val,
    after: spec_fn(int) -> Val) -> Option<Cache> decreases ps.len() {
    if ps.len() == 0 { Some(c) } else {
        match cfold(c, ps.drop_last(), k, before, after) {
            Some(c1) => step(c1, convert(ps.last(), before, after), k, after),
            None => None,
        }
    }
}

pub open spec fn cache_of(v: Val) -> Cache {
    match v { Val::Text(_, t) => Cache::Str(t), Val::Bytes(b) => Cache::Bytes(b), Val::Absent => Cache::Missing }
}

pub open spec fn resets(p: P, k: int, before: spec_fn(int) -> Val, after: spec_fn(int) -> Val) -> bool {
    p.key == k && (convert(p, before, after).act is PutText || p.act is DelMap || p.act is PutOther)
}

// Last non-Conflict map action for k.
pub open spec fn lnc(ps: Seq<P>, k: int) -> Option<Act> decreases ps.len() {
    if ps.len() == 0 { None } else if ps.last().key == k && is_map(ps.last().act)
        && !(ps.last().act is Conflict) { Some(ps.last().act) } else { lnc(ps.drop_last(), k) }
}

// TRUSTED: Automerge patch contract for one sync message (PATCH_DESIGN.md).
pub open spec fn am_contract(ps: Seq<P>, m: int, k: int, before: spec_fn(int) -> Val,
    after: spec_fn(int) -> Val) -> bool {
    &&& 0 <= m <= ps.len()
    &&& forall|i: int| 0 <= i < m ==> is_map(#[trigger] ps[i].act)
    &&& forall|i: int| m <= i < ps.len() ==> (#[trigger] ps[i].act) is Ed
    &&& {
        let maps = ps.subrange(0, m);
        let es = edits_of(ps.subrange(m, ps.len() as int), k);
        match after(k) {
            Val::Text(o, t) => {
                &&& forall|i: int| 0 <= i < m && #[trigger] ps[i].key == k ==>
                        !(ps[i].act is PutBytes) && !(ps[i].act is PutOther)
                &&& if exists|i: int| 0 <= i < m && #[trigger] resets(ps[i], k, before, after) {
                        fold(seq![], es) == Some(t)
                    } else {
                        before(k) is Text && before(k)->Text_0 == o
                            && fold(before(k)->Text_1, es) == Some(t)
                    }
            }
            Val::Bytes(b) => es.len() == 0 && (lnc(maps, k) == Some(Act::PutBytes(b))
                || (lnc(maps, k) is None && before(k) == Val::Bytes(b))),
            Val::Absent => es.len() == 0 && (match lnc(maps, k) {
                Some(Act::PutBytes(_)) => false, Some(_) => true, None => before(k) is Absent }),
        }
    }
}

proof fn lemma_append(c: Cache, a: Seq<P>, b: Seq<P>, k: int, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    ensures cfold(c, a + b, k, be, af) == match cfold(c, a, k, be, af) {
        Some(c1) => cfold(c1, b, k, be, af), None => None }
    decreases b.len()
{
    if b.len() == 0 { assert(a + b =~= a); } else {
        lemma_append(c, a, b.drop_last(), k, be, af);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        match cfold(c, a, k, be, af) { Some(c1) => {}, None => {} }
    }
}

proof fn lemma_text_maps(c: Cache, ps: Seq<P>, k: int, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires af(k) is Text,
        forall|i: int| 0 <= i < ps.len() ==> is_map(#[trigger] ps[i].act),
        forall|i: int| 0 <= i < ps.len() && #[trigger] ps[i].key == k ==>
            !(ps[i].act is PutBytes) && !(ps[i].act is PutOther),
    ensures cfold(c, ps, k, be, af) == Some(
        if exists|i: int| 0 <= i < ps.len() && #[trigger] resets(ps[i], k, be, af) { Cache::Str(seq![]) } else { c })
    decreases ps.len()
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies is_map(#[trigger] q[i].act) by { assert(q[i] == ps[i]); }
        assert forall|i: int| 0 <= i < q.len() && #[trigger] q[i].key == k implies
            !(q[i].act is PutBytes) && !(q[i].act is PutOther) by { assert(q[i] == ps[i]); }
        lemma_text_maps(c, q, k, be, af);
        let l = ps.len() - 1;
        assert(ps.last() == ps[l]);
        if exists|i: int| 0 <= i < ps.len() && #[trigger] resets(ps[i], k, be, af) {
            if !(exists|i: int| 0 <= i < q.len() && #[trigger] resets(q[i], k, be, af)) {
                let i = choose|i: int| 0 <= i < ps.len() && #[trigger] resets(ps[i], k, be, af);
                if i < l { assert(q[i] == ps[i]); assert(resets(q[i], k, be, af)); }
            } else {
                let i = choose|i: int| 0 <= i < q.len() && #[trigger] resets(q[i], k, be, af);
                assert(q[i] == ps[i]); assert(resets(ps[i], k, be, af));
            }
        } else {
            assert forall|i: int| 0 <= i < q.len() implies !#[trigger] resets(q[i], k, be, af) by {
                assert(q[i] == ps[i]); assert(!resets(ps[i], k, be, af)); }
            assert(!resets(ps[l], k, be, af));
        }
    }
}

proof fn lemma_other_maps(c: Cache, ps: Seq<P>, k: int, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires !(af(k) is Text), forall|i: int| 0 <= i < ps.len() ==> is_map(#[trigger] ps[i].act),
    ensures cfold(c, ps, k, be, af) == Some(match lnc(ps, k) {
        None => c, Some(Act::PutBytes(b)) => Cache::Bytes(b), Some(_) => Cache::Missing })
    decreases ps.len()
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies is_map(#[trigger] q[i].act) by { assert(q[i] == ps[i]); }
        assert(is_map(ps[ps.len() - 1].act));
        lemma_other_maps(c, q, k, be, af);
    }
}

proof fn lemma_texts(c: Cache, ps: Seq<P>, k: int, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i].act) is Ed,
    ensures
        edits_of(ps, k).len() == 0 ==> cfold(c, ps, k, be, af) == Some(c),
        c is Str ==> cfold(c, ps, k, be, af) == match fold(c->Str_0, edits_of(ps, k)) {
            Some(t) => Some(Cache::Str(t)), None => None },
    decreases ps.len()
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i].act) is Ed by { assert(q[i] == ps[i]); }
        assert(ps[ps.len() - 1].act is Ed);
        lemma_texts(c, q, k, be, af);
        if ps.last().key == k { assert(edits_of(ps, k).drop_last() =~= edits_of(q, k)); }
    }
}

// THEOREM (cache): starting from cache == doc before, the cache after the message equals the
// doc after it at every key, and no `expect` panics.
proof fn theorem_cache(ps: Seq<P>, m: int, k: int, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires am_contract(ps, m, k, be, af),
    ensures cfold(cache_of(be(k)), ps, k, be, af) == Some(cache_of(af(k))),
{
    let maps = ps.subrange(0, m);
    let texts = ps.subrange(m, ps.len() as int);
    assert(ps =~= maps + texts);
    lemma_append(cache_of(be(k)), maps, texts, k, be, af);
    assert forall|i: int| 0 <= i < maps.len() implies is_map(#[trigger] maps[i].act) by { assert(maps[i] == ps[i]); }
    assert forall|i: int| 0 <= i < texts.len() implies (#[trigger] texts[i].act) is Ed by { assert(texts[i] == ps[m + i]); }
    if af(k) is Text {
        assert forall|i: int| 0 <= i < maps.len() && #[trigger] maps[i].key == k implies
            !(maps[i].act is PutBytes) && !(maps[i].act is PutOther) by { assert(maps[i] == ps[i]); assert(ps[i].key == k); }
        lemma_text_maps(cache_of(be(k)), maps, k, be, af);
        if exists|i: int| 0 <= i < m && #[trigger] resets(ps[i], k, be, af) {
            let i = choose|i: int| 0 <= i < m && #[trigger] resets(ps[i], k, be, af);
            assert(maps[i] == ps[i]); assert(resets(maps[i], k, be, af));
            lemma_texts(Cache::Str(seq![]), texts, k, be, af);
        } else {
            assert forall|i: int| 0 <= i < maps.len() implies !#[trigger] resets(maps[i], k, be, af) by {
                assert(maps[i] == ps[i]); assert(!resets(ps[i], k, be, af)); }
            lemma_texts(cache_of(be(k)), texts, k, be, af);
        }
    } else {
        lemma_other_maps(cache_of(be(k)), maps, k, be, af);
        let mid = cfold(cache_of(be(k)), maps, k, be, af).unwrap();
        lemma_texts(mid, texts, k, be, af);
    }
}

// Daemon editor path (file open in an editor, before(k) is Text(_, tb), the editor holds tb).
// FileRemoval: file_deltas.retain(other files) then push delete(|content before|);
// FileChange: push. Bytes are not sent to editors (out of scope: contract forbids for k).
pub enum D { DelAll(nat), E(Edit) }

pub open spec fn dstep(ds: Seq<D>, p: P, k: int, tb: Seq<char>) -> Seq<D> {
    if p.key != k { ds } else {
        match p.act {
            Act::PutText(_) | Act::PutOther | Act::DelMap => seq![D::DelAll(tb.len())],
            Act::Ed(e) => ds.push(D::E(e)),
            _ => ds,
        }
    }
}

pub open spec fn dfold(ps: Seq<P>, k: int, tb: Seq<char>, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    -> Seq<D> decreases ps.len() {
    if ps.len() == 0 { seq![] } else { dstep(dfold(ps.drop_last(), k, tb, be, af), convert(ps.last(), be, af), k, tb) }
}

pub open spec fn eapply(s: Seq<char>, d: D) -> Option<Seq<char>> {
    match d { D::DelAll(n) => apply(s, Edit::Del(0, n)), D::E(e) => apply(s, e) }
}

pub open spec fn efold(s: Seq<char>, ds: Seq<D>) -> Option<Seq<char>> decreases ds.len() {
    if ds.len() == 0 { Some(s) } else {
        match efold(s, ds.drop_last()) { Some(t) => eapply(t, ds.last()), None => None }
    }
}

proof fn lemma_dmaps(ps: Seq<P>, k: int, tb: Seq<char>, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires forall|i: int| 0 <= i < ps.len() ==> is_map(#[trigger] ps[i].act),
        !(af(k) is Bytes),
    ensures dfold(ps, k, tb, be, af) == if exists|i: int| 0 <= i < ps.len() && #[trigger] resets(ps[i], k, be, af)
        { seq![D::DelAll(tb.len())] } else { Seq::<D>::empty() }
    decreases ps.len()
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        let l = ps.len() - 1;
        assert(ps.last() == ps[l]);
        assert forall|i: int| 0 <= i < q.len() implies is_map(#[trigger] q[i].act) by { assert(q[i] == ps[i]); }
        lemma_dmaps(q, k, tb, be, af);
        assert(is_map(ps[l].act));
        let cl = convert(ps[l], be, af);
        if resets(ps[l], k, be, af) {
            assert(cl.key == k && (cl.act is PutText || cl.act is DelMap || cl.act is PutOther));
        } else {
            assert(dstep(dfold(q, k, tb, be, af), cl, k, tb) == dfold(q, k, tb, be, af));
        }
        if exists|i: int| 0 <= i < ps.len() && #[trigger] resets(ps[i], k, be, af) {
            if !resets(ps[l], k, be, af) {
                let i = choose|i: int| 0 <= i < ps.len() && #[trigger] resets(ps[i], k, be, af);
                assert(q[i] == ps[i]); assert(resets(q[i], k, be, af));
            }
        } else {
            assert forall|i: int| 0 <= i < q.len() implies !#[trigger] resets(q[i], k, be, af) by {
                assert(q[i] == ps[i]); assert(!resets(ps[i], k, be, af)); }
        }
    }
}

pub open spec fn emap(es: Seq<Edit>) -> Seq<D> { es.map_values(|e: Edit| D::E(e)) }

proof fn lemma_dtexts(pre: Seq<D>, ps: Seq<P>, k: int, tb: Seq<char>, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i].act) is Ed,
    ensures dfold_from(pre, ps, k, tb, be, af) == pre + emap(edits_of(ps, k))
    decreases ps.len()
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i].act) is Ed by { assert(q[i] == ps[i]); }
        assert(ps[ps.len() - 1].act is Ed);
        lemma_dtexts(pre, q, k, tb, be, af);
        assert(pre + emap(edits_of(ps, k)) =~= if ps.last().key == k {
            (pre + emap(edits_of(q, k))).push(D::E(ps.last().act->Ed_0)) } else { pre + emap(edits_of(q, k)) });
    }
}

pub open spec fn dfold_from(pre: Seq<D>, ps: Seq<P>, k: int, tb: Seq<char>, be: spec_fn(int) -> Val,
    af: spec_fn(int) -> Val) -> Seq<D> decreases ps.len() {
    if ps.len() == 0 { pre } else { dstep(dfold_from(pre, ps.drop_last(), k, tb, be, af), convert(ps.last(), be, af), k, tb) }
}

proof fn lemma_dfold_append(a: Seq<P>, b: Seq<P>, k: int, tb: Seq<char>, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    ensures dfold(a + b, k, tb, be, af) == dfold_from(dfold(a, k, tb, be, af), b, k, tb, be, af)
    decreases b.len()
{
    if b.len() == 0 { assert(a + b =~= a); } else {
        lemma_dfold_append(a, b.drop_last(), k, tb, be, af);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

proof fn lemma_efold_e(s: Seq<char>, es: Seq<Edit>)
    ensures efold(s, emap(es)) == fold(s, es)
    decreases es.len()
{
    if es.len() > 0 {
        lemma_efold_e(s, es.drop_last());
        assert(emap(es).drop_last() =~= emap(es.drop_last()));
    }
}

proof fn lemma_efold_delall(tb: Seq<char>, es: Seq<Edit>)
    ensures efold(tb, seq![D::DelAll(tb.len())] + emap(es)) == fold(seq![], es)
    decreases es.len()
{
    let x = seq![D::DelAll(tb.len())];
    if es.len() == 0 {
        assert(x + emap(es) =~= x);
        assert(x.drop_last() =~= Seq::<D>::empty());
        assert(tb.subrange(0, 0) + tb.subrange(tb.len() as int, tb.len() as int) =~= Seq::<char>::empty());
        assert(x.last() == D::DelAll(tb.len()));
        assert(efold(tb, x.drop_last()) == Some(tb));
        assert(eapply(tb, D::DelAll(tb.len())) == Some(Seq::<char>::empty()));
        assert(efold(tb, x) == Some(Seq::<char>::empty()));
        assert(fold(Seq::<char>::empty(), es) == Some(Seq::<char>::empty()));
    } else {
        lemma_efold_delall(tb, es.drop_last());
        let y = x + emap(es);
        assert(y.drop_last() =~= x + emap(es.drop_last()));
        assert(y.last() == D::E(es.last()));
        assert(efold(tb, y) == match efold(tb, y.drop_last()) { Some(t) => eapply(t, y.last()), None => None });
    }
}

// THEOREM (editor): the editor, holding the doc's text before the message, ends at the doc's
// text after it ("" if the file was deleted: the daemon then re-creates it empty).
proof fn theorem_editor(ps: Seq<P>, m: int, k: int, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires am_contract(ps, m, k, be, af), be(k) is Text, !(af(k) is Bytes),
    ensures efold(be(k)->Text_1, dfold(ps, k, be(k)->Text_1, be, af))
        == Some(match af(k) { Val::Text(_, t) => t, _ => Seq::<char>::empty() }),
{
    let tb = be(k)->Text_1;
    let maps = ps.subrange(0, m);
    let texts = ps.subrange(m, ps.len() as int);
    assert(ps =~= maps + texts);
    assert forall|i: int| 0 <= i < maps.len() implies is_map(#[trigger] maps[i].act) by { assert(maps[i] == ps[i]); }
    assert forall|i: int| 0 <= i < texts.len() implies (#[trigger] texts[i].act) is Ed by { assert(texts[i] == ps[m + i]); }
    lemma_dfold_append(maps, texts, k, tb, be, af);
    lemma_dmaps(maps, k, tb, be, af);
    let pre = dfold(maps, k, tb, be, af);
    lemma_dtexts(pre, texts, k, tb, be, af);
    let es = edits_of(texts, k);
    let has = exists|i: int| 0 <= i < maps.len() && #[trigger] resets(maps[i], k, be, af);
    let hasp = exists|i: int| 0 <= i < m && #[trigger] resets(ps[i], k, be, af);
    assert(has == hasp) by {
        if has { let i = choose|i: int| 0 <= i < maps.len() && #[trigger] resets(maps[i], k, be, af);
            assert(maps[i] == ps[i]); assert(resets(ps[i], k, be, af)); }
        if hasp { let i = choose|i: int| 0 <= i < m && #[trigger] resets(ps[i], k, be, af);
            assert(maps[i] == ps[i]); assert(resets(maps[i], k, be, af)); }
    }
    if has { lemma_efold_delall(tb, es); } else {
        assert(pre + emap(es) =~= emap(es));
        lemma_efold_e(tb, es);
        if af(k) is Absent {
            // Absent and no reset: lnc must be None (DelMap/PutText/PutOther reset), so before Absent: contradiction.
            lemma_lnc_reset(maps, k, be, af);
        }
    }
}

proof fn lemma_lnc_reset(ps: Seq<P>, k: int, be: spec_fn(int) -> Val, af: spec_fn(int) -> Val)
    requires !(af(k) is Text), forall|i: int| 0 <= i < ps.len() ==> is_map(#[trigger] ps[i].act),
    ensures (lnc(ps, k) is Some && !(lnc(ps, k)->Some_0 is PutBytes)) ==>
        exists|i: int| 0 <= i < ps.len() && #[trigger] resets(ps[i], k, be, af)
    decreases ps.len()
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        let l = ps.len() - 1;
        assert(ps.last() == ps[l]);
        assert(is_map(ps[l].act));
        assert forall|i: int| 0 <= i < q.len() implies is_map(#[trigger] q[i].act) by { assert(q[i] == ps[i]); }
        lemma_lnc_reset(q, k, be, af);
        if lnc(ps, k) is Some && !(lnc(ps, k)->Some_0 is PutBytes) {
            if ps[l].key == k && !(ps[l].act is Conflict) { assert(resets(ps[l], k, be, af)); } else {
                let i = choose|i: int| 0 <= i < q.len() && #[trigger] resets(q[i], k, be, af);
                assert(q[i] == ps[i]); assert(resets(ps[i], k, be, af));
            }
        }
    }
}

// Non-vacuity: a concrete message where the visible object is switched by a Conflict only
// (the case replaced_text_objects_as_puts exists for) satisfies the contract.
proof fn example_conflict_switch() {
    let be = |k: int| if k == 0 { Val::Text(1, seq!['o']) } else { Val::Absent };
    let af = |k: int| if k == 0 { Val::Text(2, seq!['n']) } else { Val::Absent };
    let ps = seq![P { key: 0, act: Act::Conflict }, P { key: 0, act: Act::Ed(Edit::Splice(0, seq!['n'])) }];
    assert(resets(ps[0], 0, be, af));
    let t = ps.subrange(1, 2);
    assert(t.drop_last() =~= Seq::<P>::empty());
    assert(edits_of(t.drop_last(), 0) =~= Seq::<Edit>::empty());
    assert(t.last() == ps[1]);
    assert(edits_of(t, 0) =~= seq![Edit::Splice(0, seq!['n'])]);
    assert(ps[0].act is Conflict && ps[1].act is Ed);
    assert(forall|i: int| 0 <= i < 1 ==> is_map(#[trigger] ps[i].act));
    assert(forall|i: int| 1 <= i < 2 ==> (#[trigger] ps[i].act) is Ed);
    assert(seq![Edit::Splice(0, seq!['n'])].drop_last() =~= Seq::<Edit>::empty());
    assert(Seq::<char>::empty().subrange(0, 0) + seq!['n'] + Seq::<char>::empty().subrange(0, 0) =~= seq!['n']);
    let es = edits_of(t, 0);
    assert(es.drop_last() =~= Seq::<Edit>::empty());
    assert(es.last() == Edit::Splice(0, seq!['n']));
    assert(fold(Seq::<char>::empty(), es.drop_last()) == Some(Seq::<char>::empty()));
    assert(apply(Seq::<char>::empty(), Edit::Splice(0, seq!['n'])) == Some(seq!['n']));
    assert(fold(Seq::<char>::empty(), es) == Some(seq!['n']));
    assert(exists|i: int| 0 <= i < 1 && #[trigger] resets(ps[i], 0, be, af));
    assert(forall|i: int| 0 <= i < 1 && #[trigger] ps[i].key == 0 ==>
        !(ps[i].act is PutBytes) && !(ps[i].act is PutOther));
    assert(am_contract(ps, 1, 0, be, af));
    theorem_cache(ps, 1, 0, be, af);
    theorem_editor(ps, 1, 0, be, af);
}

}
}
mod bnd {
// (authored by agents) Verus model of document.rs cache maintenance (receive_sync_message_log_patches)
use vstd::prelude::*;
verus! {

pub type Path = nat;
pub enum Entry { Text(Seq<int>), Bytes(Seq<int>) }
pub type View = Map<Path, Entry>;

pub open spec fn get(m: View, p: Path) -> Option<Entry> {
    if m.dom().contains(p) { Some(m[p]) } else { None }
}
pub open spec fn is_txt(m: View, p: Path) -> bool {
    m.dom().contains(p) && m[p] is Text
}
/// text of p, "" if p is absent or bytes (what the cache code does for FileChange on a missing/bytes entry)
pub open spec fn txt(m: View, p: Path) -> Seq<int> {
    if is_txt(m, p) { m[p]->Text_0 } else { Seq::empty() }
}
pub open spec fn rep(t: Seq<int>, i: int, n: int, s: Seq<int>) -> Seq<int> {
    t.subrange(0, i) + s + t.subrange(i + n, t.len() as int)
}
pub open spec fn rep_ok(t: Seq<int>, i: int, n: int) -> bool {
    0 <= i && 0 <= n && i + n <= t.len()
}

/// Abstract Automerge patch, already in the shape types.rs accepts
/// (PutText = PutMap(Text) incl. the replaced_text_objects_as_puts rewrite; Conflict = Conflict).
pub enum Patch {
    PutText(Path),
    PutBytes(Path, Seq<int>),
    Delete(Path),
    Splice(Path, int, Seq<int>),
    DelSeq(Path, int, int),
    Conflict(Path),
}

/// ASSUMED semantics of a patch (Automerge patch log replayed on the previous visible state).
pub open spec fn step_view(v: View, pt: Patch) -> Option<View> {
    match pt {
        Patch::PutText(p) => Some(v.insert(p, Entry::Text(Seq::empty()))),
        Patch::PutBytes(p, b) => Some(v.insert(p, Entry::Bytes(b))),
        Patch::Delete(p) => Some(v.remove(p)),
        Patch::Splice(p, i, s) =>
            if is_txt(v, p) && rep_ok(txt(v, p), i, 0) {
                Some(v.insert(p, Entry::Text(rep(txt(v, p), i, 0, s))))
            } else { None },
        Patch::DelSeq(p, i, n) =>
            if is_txt(v, p) && rep_ok(txt(v, p), i, n) {
                Some(v.insert(p, Entry::Text(rep(txt(v, p), i, n, Seq::empty()))))
            } else { None },
        Patch::Conflict(_) => Some(v),
    }
}

pub open spec fn replay(v: View, ps: Seq<Patch>) -> Option<View>
    decreases ps.len(),
{
    if ps.len() == 0 { Some(v) } else {
        match step_view(v, ps[0]) {
            Some(v1) => replay(v1, ps.drop_first()),
            None => None,
        }
    }
}

/// Cache update performed by the Rust code for one effect; `f` is the document AFTER the whole
/// message (the code consults text_obj(path) on the final document for FileRemoval).
pub open spec fn gfin(f: View, p: Path) -> Option<Entry> {
    if is_txt(f, p) { Some(Entry::Text(Seq::empty())) } else { None }
}
pub open spec fn cache_set(c: View, p: Path, o: Option<Entry>) -> View {
    match o { Some(e) => c.insert(p, e), None => c.remove(p) }
}
pub open spec fn cache_step(c: View, f: View, pt: Patch) -> View {
    match pt {
        Patch::PutText(p) => cache_set(c, p, gfin(f, p)),
        Patch::Delete(p) => cache_set(c, p, gfin(f, p)),
        Patch::PutBytes(p, b) => c.insert(p, Entry::Bytes(b)),
        Patch::Splice(p, i, s) => c.insert(p, Entry::Text(rep(txt(c, p), i, 0, s))),
        Patch::DelSeq(p, i, n) => c.insert(p, Entry::Text(rep(txt(c, p), i, n, Seq::empty()))),
        Patch::Conflict(_) => c,
    }
}
/// The delta applied to the cache text must fit (else the Rust code panics).
pub open spec fn cache_fits(c: View, pt: Patch) -> bool {
    match pt {
        Patch::Splice(p, i, _) => rep_ok(txt(c, p), i, 0),
        Patch::DelSeq(p, i, n) => rep_ok(txt(c, p), i, n),
        _ => true,
    }
}

pub open spec fn rel_at(c: View, v: View, f: View, p: Path) -> bool {
    get(c, p) == get(v, p)
    || (get(c, p) == gfin(f, p)
        && (get(v, p) is None || get(v, p) == Some(Entry::Text(Seq::<int>::empty()))))
}
pub open spec fn rel(c: View, v: View, f: View) -> bool {
    forall|p: Path| #[trigger] rel_at(c, v, f, p)
}

pub proof fn step_preserves(c: View, v: View, f: View, pt: Patch)
    requires rel(c, v, f), step_view(v, pt) is Some,
    ensures
        cache_fits(c, pt),
        rel(cache_step(c, f, pt), step_view(v, pt)->Some_0, f),
{
    let v1 = step_view(v, pt)->Some_0;
    let c1 = cache_step(c, f, pt);
    // the text of c at the touched path equals that of v (both absent/empty or equal)
    match pt {
        Patch::Splice(p, _, _) | Patch::DelSeq(p, _, _) => {
            assert(rel_at(c, v, f, p));
            assert(txt(c, p) == txt(v, p));
        }
        _ => {}
    }
    assert forall|q: Path| #[trigger] rel_at(c1, v1, f, q) by {
        assert(rel_at(c, v, f, q));
        match pt {
            Patch::PutText(p) | Patch::Delete(p) => {
                if q == p {
                    if is_txt(f, p) { assert(get(c1, q) == get(v1, q) || true); }
                }
            }
            Patch::Splice(p, i, s) => {
                if q == p { assert(get(c1, q) == get(v1, q)); }
            }
            Patch::DelSeq(p, i, n) => {
                if q == p { assert(get(c1, q) == get(v1, q)); }
            }
            _ => {}
        }
    }
}

/// Final theorem: if the cache starts equal to the document, then after the cache is updated with
/// every effect of a message whose patches replay to f, the cache equals f.
pub proof fn replay_preserves(c: View, v: View, f: View, ps: Seq<Patch>)
    requires rel(c, v, f), replay(v, ps) == Some(f),
    ensures forall|p: Path| #[trigger] get(fold_cache(c, f, ps), p) == get(f, p),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert forall|p: Path| #[trigger] get(c, p) == get(f, p) by {
            assert(rel_at(c, f, f, p));
        }
    } else {
        let v1 = step_view(v, ps[0])->Some_0;
        step_preserves(c, v, f, ps[0]);
        replay_preserves(cache_step(c, f, ps[0]), v1, f, ps.drop_first());
    }
}

pub open spec fn fold_cache(c: View, f: View, ps: Seq<Patch>) -> View
    decreases ps.len(),
{
    if ps.len() == 0 { c } else { fold_cache(cache_step(c, f, ps[0]), f, ps.drop_first()) }
}

// ======================= daemon.rs: ReceiveSyncMessage handling =======================

pub struct Rep { pub i: int, pub n: int, pub s: Seq<int> }
pub open spec fn app(t: Seq<int>, r: Rep) -> Seq<int> { rep(t, r.i, r.n, r.s) }
pub open spec fn app_all(t: Seq<int>, ds: Seq<Rep>) -> Seq<int>
    decreases ds.len(),
{
    if ds.len() == 0 { t } else { app(app_all(t, ds.drop_last()), ds.last()) }
}
pub open spec fn app_ok(t: Seq<int>, ds: Seq<Rep>) -> bool
    decreases ds.len(),
{
    if ds.len() == 0 { true } else {
        app_ok(t, ds.drop_last())
            && rep_ok(app_all(t, ds.drop_last()), ds.last().i, ds.last().n)
    }
}
proof fn app_push(t: Seq<int>, ds: Seq<Rep>, r: Rep)
    ensures
        app_all(t, ds.push(r)) == app(app_all(t, ds), r),
        app_ok(t, ds.push(r)) == (app_ok(t, ds) && rep_ok(app_all(t, ds), r.i, r.n)),
{
    assert(ds.push(r).drop_last() =~= ds);
}

/// Daemon state touched while handling one ReceiveSyncMessage.
/// `own` holds (editor, path) pairs: the editor has the file open (OTServer present).
pub struct D {
    pub cache: View,           // Document.files == the CRDT (revival keeps them equal)
    pub view: View,            // ghost: CRDT state after the patches processed so far
    pub own: Set<(nat, nat)>,
    pub deltas: Map<Path, Seq<Rep>>, // file_deltas, grouped per path (editors treat paths independently)
    pub disk: View,
    pub pend: Set<Path>,       // paths in file_deltas (written after the loop)
    pub done: Set<Path>,       // ghost: paths touched so far
}

/// Constants of one message: excluded paths, buffers at the start, CRDT before and after.
pub struct K { pub excl: spec_fn(Path) -> bool, pub buf0: Map<(nat, nat), Seq<int>>, pub c0: View, pub f: View }

pub open spec fn owned_any(own: Set<(nat, nat)>, p: Path) -> bool {
    exists|e: nat| #[trigger] own.contains((e, p))
}
pub open spec fn inval(own: Set<(nat, nat)>, p: Path) -> Set<(nat, nat)> {
    own.filter(|k: (nat, nat)| k.1 != p)
}
pub open spec fn dl(d: D, p: Path) -> Seq<Rep> {
    if d.deltas.dom().contains(p) { d.deltas[p] } else { Seq::empty() }
}
/// write_file when git is not running: writes the cache text/bytes, does nothing if the cache lacks the path.
pub open spec fn wr(disk: View, cache: View, p: Path) -> View {
    if cache.dom().contains(p) { disk.insert(p, cache[p]) } else { disk }
}

/// One effect of the `for patch_effect in patch_effects` loop in daemon.rs (git not running).
pub open spec fn dstep(k: K, d: D, pt: Patch) -> D {
    let v1 = step_view(d.view, pt)->Some_0;
    match pt {
        Patch::Splice(p, i, s) => D {
            view: v1,
            deltas: d.deltas.insert(p, dl(d, p).push(Rep { i, n: 0, s })),
            pend: d.pend.insert(p), done: d.done.insert(p), ..d },
        Patch::DelSeq(p, i, n) => D {
            view: v1,
            deltas: d.deltas.insert(p, dl(d, p).push(Rep { i, n, s: Seq::empty() })),
            pend: d.pend.insert(p), done: d.done.insert(p), ..d },
        Patch::PutBytes(p, _) => D {
            view: v1, own: inval(d.own, p),
            disk: if (k.excl)(p) { d.disk } else { wr(d.disk, d.cache, p) },
            done: d.done.insert(p), ..d },
        Patch::Conflict(_) => D { view: v1, ..d },
        Patch::PutText(p) | Patch::Delete(p) =>
            if (k.excl)(p) { D { view: v1, done: d.done.insert(p), ..d } }
            else if !owned_any(d.own, p) {
                if d.cache.dom().contains(p) {
                    D { view: v1, disk: wr(d.disk, d.cache, p), done: d.done.insert(p), ..d }
                } else {
                    D { view: v1, disk: d.disk.remove(p), done: d.done.insert(p), ..d }
                }
            } else {
                // editor owns it: replace earlier deltas by "delete all previous content", bring back empty file
                let before = txt(k.c0, p).len() as int;
                D { view: v1,
                    deltas: d.deltas.insert(p, seq![Rep { i: 0, n: before, s: Seq::empty() }]),
                    cache: if d.cache.dom().contains(p) { d.cache }
                           else { d.cache.insert(p, Entry::Text(Seq::empty())) },
                    pend: d.pend.insert(p), done: d.done.insert(p), ..d }
            },
    }
}

pub open spec fn fin_dom(k: K, d: D) -> Set<Path> {
    d.disk.dom().union(d.pend.intersect(d.cache.dom()).filter(|p: Path| !(k.excl)(p)))
}
pub open spec fn fin_write(k: K, d: D) -> View {
    Map::new(
        fin_dom(k, d),
        |p: Path| if d.pend.contains(p) && d.cache.dom().contains(p) && !(k.excl)(p) { d.cache[p] }
                  else { d.disk[p] },
    )
}

pub open spec fn inv_cache(k: K, d: D) -> bool {
    forall|p: Path| #![trigger get(d.cache, p)]
        get(d.cache, p) == get(k.f, p)
        || (get(k.f, p) is None && get(d.cache, p) == Some(Entry::Text(Seq::<int>::empty())))
}
pub open spec fn inv_buf(k: K, d: D) -> bool {
    forall|e: nat, p: Path| #[trigger] d.own.contains((e, p)) ==> {
        &&& k.buf0.dom().contains((e, p))
        &&& is_txt(k.c0, p) && k.buf0[(e, p)] == txt(k.c0, p)
        &&& !(k.excl)(p)
        &&& app_ok(k.buf0[(e, p)], dl(d, p))
        &&& app_all(k.buf0[(e, p)], dl(d, p)) == txt(d.view, p)
    }
}
pub open spec fn inv_m(k: K, d: D) -> bool {
    forall|p: Path| #[trigger] owned_any(d.own, p) ==> {
        &&& (is_txt(d.view, p) || get(d.view, p) is None)
        &&& (get(d.view, p) is None ==>
                get(d.cache, p) == Some(Entry::Text(Seq::<int>::empty())) || get(k.f, p) is Some)
    }
}
pub open spec fn inv_disk(k: K, d: D) -> bool {
    forall|p: Path| #![trigger get(d.disk, p)]
        (!owned_any(d.own, p) && !(k.excl)(p)) ==> {
            if !d.done.contains(p) {
                get(d.disk, p) == get(k.c0, p)
            } else {
                get(d.disk, p) == get(d.cache, p)
                || (d.pend.contains(p) && d.cache.dom().contains(p))
                || (!d.cache.dom().contains(p) && get(d.view, p) is Some)
            }
        }
}
pub open spec fn inv_misc(k: K, d: D) -> bool {
    &&& forall|p: Path| #![trigger get(d.view, p)] !d.done.contains(p) ==> get(d.view, p) == get(k.c0, p)
    &&& forall|p: Path| #![trigger get(d.cache, p)] get(d.cache, p) != get(k.f, p) ==> d.done.contains(p)
    &&& forall|p: Path| #[trigger] d.pend.contains(p) ==> d.done.contains(p)
}
pub open spec fn inv(k: K, d: D) -> bool {
    inv_cache(k, d) && inv_buf(k, d) && inv_m(k, d) && inv_disk(k, d) && inv_misc(k, d)
}

pub open spec fn tpath(pt: Patch) -> Path {
    match pt {
        Patch::Splice(p, _, _) | Patch::DelSeq(p, _, _) | Patch::PutBytes(p, _)
        | Patch::PutText(p) | Patch::Delete(p) | Patch::Conflict(p) => p,
    }
}
proof fn dstep_done(k: K, d: D, pt: Patch)
    requires step_view(d.view, pt) is Some,
    ensures
        dstep(k, d, pt).done == (if pt is Conflict { d.done } else { d.done.insert(tpath(pt)) }),
        dstep(k, d, pt).view == step_view(d.view, pt)->Some_0,
{
    match pt {
        Patch::PutText(p) | Patch::Delete(p) => {
            if (k.excl)(p) {} else if !owned_any(d.own, p) {
                if d.cache.dom().contains(p) {} else {}
            } else {}
        }
        _ => {}
    }
}

proof fn fin_get(k: K, d: D, p: Path)
    ensures get(fin_write(k, d), p) ==
        (if d.pend.contains(p) && d.cache.dom().contains(p) && !(k.excl)(p) { Some(d.cache[p]) }
         else { get(d.disk, p) }),
{
    let fw = fin_write(k, d);
    if d.pend.contains(p) && d.cache.dom().contains(p) && !(k.excl)(p) {
        assert(fin_dom(k, d).contains(p));
    } else {
        assert(fin_dom(k, d).contains(p) == d.disk.dom().contains(p));
    }
}

proof fn inval_props(own: Set<(nat, nat)>, p: Path)
    ensures
        forall|e: nat, q: Path| #[trigger] inval(own, p).contains((e, q)) <==> (own.contains((e, q)) && q != p),
        forall|q: Path| #[trigger] owned_any(inval(own, p), q) <==> (q != p && owned_any(own, q)),
{
    assert forall|q: Path| #[trigger] owned_any(inval(own, p), q) <==> (q != p && owned_any(own, q)) by {
        if owned_any(inval(own, p), q) {
            let e = choose|e: nat| inval(own, p).contains((e, q));
            assert(own.contains((e, q)));
        }
        if q != p && owned_any(own, q) {
            let e = choose|e: nat| own.contains((e, q));
            assert(inval(own, p).contains((e, q)));
        }
    }
}

pub proof fn dstep_preserves(k: K, d: D, pt: Patch)
    requires inv(k, d), step_view(d.view, pt) is Some,
    ensures inv_cache(k, dstep(k, d, pt)), inv_buf(k, dstep(k, d, pt)), inv_m(k, dstep(k, d, pt)), inv_disk(k, dstep(k, d, pt)), inv_misc(k, dstep(k, d, pt)),
{
    let d1 = dstep(k, d, pt);
    dstep_done(k, d, pt);
    inval_props(d.own, match pt { Patch::PutBytes(p, _) => p, _ => 0 });
    match pt {
        Patch::Splice(p, i, s) => {
            let r = Rep { i, n: 0, s };
            assert forall|e: nat, q: Path| #[trigger] d1.own.contains((e, q)) implies {
                &&& k.buf0.dom().contains((e, q))
                &&& is_txt(k.c0, q) && k.buf0[(e, q)] == txt(k.c0, q)
                &&& !(k.excl)(q)
                &&& app_ok(k.buf0[(e, q)], dl(d1, q))
                &&& app_all(k.buf0[(e, q)], dl(d1, q)) == txt(d1.view, q)
            } by {
                if q == p { app_push(k.buf0[(e, q)], dl(d, p), r); }
            }
        }
        Patch::DelSeq(p, i, n) => {
            let r = Rep { i, n, s: Seq::empty() };
            assert forall|e: nat, q: Path| #[trigger] d1.own.contains((e, q)) implies {
                &&& k.buf0.dom().contains((e, q))
                &&& is_txt(k.c0, q) && k.buf0[(e, q)] == txt(k.c0, q)
                &&& !(k.excl)(q)
                &&& app_ok(k.buf0[(e, q)], dl(d1, q))
                &&& app_all(k.buf0[(e, q)], dl(d1, q)) == txt(d1.view, q)
            } by {
                if q == p { app_push(k.buf0[(e, q)], dl(d, p), r); }
            }
        }
        Patch::PutText(p) | Patch::Delete(p) => {
            if !(k.excl)(p) && owned_any(d.own, p) {
                let e = choose|e: nat| d.own.contains((e, p));
                assert(k.buf0[(e, p)] == txt(k.c0, p));
                let before = txt(k.c0, p).len() as int;
                let r = Rep { i: 0, n: before, s: Seq::empty() };
                let ds = seq![r];
                assert(ds.drop_last() =~= Seq::<Rep>::empty());
                assert(ds.last() == r);
                assert(app_all(k.buf0[(e, p)], Seq::<Rep>::empty()) == k.buf0[(e, p)]);
                assert(app_ok(k.buf0[(e, p)], Seq::<Rep>::empty()));
                assert(app_ok(k.buf0[(e, p)], ds));
                assert(app_all(k.buf0[(e, p)], ds) =~= Seq::<int>::empty());
                assert(txt(k.c0, p).subrange(0, 0) + Seq::<int>::empty() + txt(k.c0, p).subrange(before, before) =~= Seq::<int>::empty());
            }
        }
        _ => {}
    }
    assert forall|q: Path| #![trigger get(d1.cache, q)]
        get(d1.cache, q) == get(k.f, q)
        || (get(k.f, q) is None && get(d1.cache, q) == Some(Entry::Text(Seq::<int>::empty()))) by {
        assert(get(d.cache, q) == get(k.f, q)
            || (get(k.f, q) is None && get(d.cache, q) == Some(Entry::Text(Seq::<int>::empty()))));
    }
    assert forall|q: Path| #![trigger get(d1.view, q)] !d1.done.contains(q) implies get(d1.view, q) == get(k.c0, q) by {
        assert(!d.done.contains(q));
        if !(pt is Conflict) { assert(q != tpath(pt)); }
        assert(get(step_view(d.view, pt)->Some_0, q) == get(d.view, q));
    }
    assert forall|q: Path| #![trigger get(d1.cache, q)] get(d1.cache, q) != get(k.f, q) implies d1.done.contains(q) by {
        if !d.done.contains(q) { assert(get(d.cache, q) == get(k.f, q)); }
    }
    assert forall|q: Path| #[trigger] d1.pend.contains(q) implies d1.done.contains(q) by {
        if d.pend.contains(q) { assert(d.done.contains(q)); }
    }
}

pub open spec fn fold_d(k: K, d: D, ps: Seq<Patch>) -> D
    decreases ps.len(),
{
    if ps.len() == 0 { d } else {
        fold_d(k, dstep(k, d, ps[0]), ps.drop_first())
    }
}

/// State right after Document::receive_sync_message_log_patches: cache == f.
pub open spec fn init_d(k: K, own0: Set<(nat, nat)>, disk0: View) -> D {
    D { cache: k.f, view: k.c0, own: own0, deltas: Map::empty(), disk: disk0,
        pend: Set::empty(), done: Set::empty() }
}
/// Assumptions on the state before the message (invariants of the daemon between messages).
pub open spec fn pre(k: K, own0: Set<(nat, nat)>, disk0: View) -> bool {
    // an editor that owns a file holds exactly the daemon's text (in-flight OT is the concurrency proof's job)
    &&& forall|e: nat, p: Path| #[trigger] own0.contains((e, p)) ==> {
        &&& k.buf0.dom().contains((e, p))
        &&& is_txt(k.c0, p) && k.buf0[(e, p)] == txt(k.c0, p)
        &&& !(k.excl)(p)
    }
    // disk equals cache for files no editor owns (excluded paths are never mirrored)
    &&& forall|p: Path| #![trigger get(disk0, p)]
        (!owned_any(own0, p) && !(k.excl)(p)) ==> get(disk0, p) == get(k.c0, p)
}

pub proof fn init_inv(k: K, own0: Set<(nat, nat)>, disk0: View)
    requires pre(k, own0, disk0),
    ensures inv(k, init_d(k, own0, disk0)),
{
    let d = init_d(k, own0, disk0);
    assert forall|e: nat, p: Path| #[trigger] d.own.contains((e, p)) implies app_ok(k.buf0[(e, p)], dl(d, p)) by {
        assert(dl(d, p) =~= Seq::<Rep>::empty());
    }
    assert forall|e: nat, p: Path| #[trigger] d.own.contains((e, p)) implies
        app_all(k.buf0[(e, p)], dl(d, p)) == txt(d.view, p) by {
        assert(dl(d, p) =~= Seq::<Rep>::empty());
    }
}

pub proof fn run(k: K, d: D, ps: Seq<Patch>)
    requires inv(k, d), replay(d.view, ps) == Some(k.f),
    ensures inv(k, fold_d(k, d, ps)), fold_d(k, d, ps).view == k.f,
    decreases ps.len(),
{
    if ps.len() > 0 {
        dstep_preserves(k, d, ps[0]);
        dstep_done(k, d, ps[0]);
        run(k, dstep(k, d, ps[0]), ps.drop_first());
    }
}

/// Main theorem for one ReceiveSyncMessage (git not running, writes succeed).
pub proof fn receive_sync_message_correct(
    k: K, own0: Set<(nat, nat)>, disk0: View, ps: Seq<Patch>,
)
    requires pre(k, own0, disk0), replay(k.c0, ps) == Some(k.f),
    ensures ({
        let dn = fold_d(k, init_d(k, own0, disk0), ps);
        // (1) cache = CRDT: equals the received document, plus empty files brought back for editors
        &&& (forall|p: Path| #![trigger get(dn.cache, p)]
                get(dn.cache, p) == get(k.f, p)
                || (get(k.f, p) is None
                    && get(dn.cache, p) == Some(Entry::Text(Seq::<int>::empty()))))
        // (2) every editor still owning a file: its buffer after the forwarded edits = cache text
        &&& (forall|e: nat, p: Path| #[trigger] dn.own.contains((e, p)) ==> {
                &&& is_txt(dn.cache, p)
                &&& app_ok(k.buf0[(e, p)], dl(dn, p))
                &&& app_all(k.buf0[(e, p)], dl(dn, p)) == txt(dn.cache, p)
            })
        // (3) after the writes, disk = cache for every non-excluded file no editor owns
        &&& (forall|p: Path| #![trigger get(fin_write(k, dn), p)]
                (!owned_any(dn.own, p) && !(k.excl)(p)) ==> get(fin_write(k, dn), p) == get(dn.cache, p))
    }),
{
    init_inv(k, own0, disk0);
    run(k, init_d(k, own0, disk0), ps);
    let dn = fold_d(k, init_d(k, own0, disk0), ps);
    assert forall|e: nat, p: Path| #[trigger] dn.own.contains((e, p)) implies {
        &&& is_txt(dn.cache, p)
        &&& app_ok(k.buf0[(e, p)], dl(dn, p))
        &&& app_all(k.buf0[(e, p)], dl(dn, p)) == txt(dn.cache, p)
    } by {
        assert(owned_any(dn.own, p));
    }
    let fw = fin_write(k, dn);
    assert forall|p: Path| #![trigger get(fw, p)]
        (!owned_any(dn.own, p) && !(k.excl)(p)) implies get(fw, p) == get(dn.cache, p) by {
        if !owned_any(dn.own, p) && !(k.excl)(p) {
            fin_get(k, dn, p);
            assert(get(dn.view, p) == get(k.f, p));
            if !dn.done.contains(p) {
                assert(get(dn.view, p) == get(k.c0, p));
                assert(get(dn.cache, p) == get(k.f, p));
                assert(!dn.pend.contains(p));
            } else if !(dn.pend.contains(p) && dn.cache.dom().contains(p)) {
                if !dn.cache.dom().contains(p) && get(dn.view, p) is Some {
                    assert(get(dn.cache, p) is None);
                }
            }
        }
    }
}

// ======================= message sequences (cache layer) =======================
// Across messages the cache may differ from the CRDT: a file revived as empty text for an editor
// is absent from the CRDT. `drift` is the exact relation this allows.
pub open spec fn drift(c: View, v: View) -> bool {
    forall|p: Path| #![trigger get(c, p)]
        get(c, p) == get(v, p) || (get(v, p) is None && get(c, p) == Some(Entry::Text(Seq::<int>::empty())))
}
pub open spec fn rel2_at(c: View, v: View, f: View, p: Path) -> bool {
    rel_at(c, v, f, p) || (get(v, p) is None && get(c, p) == Some(Entry::Text(Seq::<int>::empty())))
}
pub open spec fn rel2(c: View, v: View, f: View) -> bool {
    forall|p: Path| #[trigger] rel2_at(c, v, f, p)
}

pub proof fn step_preserves2(c: View, v: View, f: View, pt: Patch)
    requires rel2(c, v, f), step_view(v, pt) is Some,
    ensures
        cache_fits(c, pt),
        rel2(cache_step(c, f, pt), step_view(v, pt)->Some_0, f),
{
    let v1 = step_view(v, pt)->Some_0;
    let c1 = cache_step(c, f, pt);
    match pt {
        Patch::Splice(p, _, _) | Patch::DelSeq(p, _, _) => {
            assert(rel2_at(c, v, f, p));
            assert(txt(c, p) == txt(v, p));
        }
        _ => {}
    }
    assert forall|q: Path| #[trigger] rel2_at(c1, v1, f, q) by {
        assert(rel2_at(c, v, f, q));
    }
}

/// Over a whole message the cache stays within `drift` of the CRDT, starting from any drifted cache.
pub proof fn replay_preserves2(c: View, v: View, f: View, ps: Seq<Patch>)
    requires rel2(c, v, f), replay(v, ps) == Some(f),
    ensures drift(fold_cache(c, f, ps), f),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert forall|p: Path| #![trigger get(c, p)] get(c, p) == get(f, p)
            || (get(f, p) is None && get(c, p) == Some(Entry::Text(Seq::<int>::empty()))) by {
            assert(rel2_at(c, f, f, p));
        }
    } else {
        let v1 = step_view(v, ps[0])->Some_0;
        step_preserves2(c, v, f, ps[0]);
        replay_preserves2(cache_step(c, f, ps[0]), v1, f, ps.drop_first());
    }
}

pub proof fn drift_rel2(c: View, v: View, f: View)
    requires drift(c, v),
    ensures rel2(c, v, f),
{
    assert forall|p: Path| #[trigger] rel2_at(c, v, f, p) by {
        assert(get(c, p) == get(v, p) || (get(v, p) is None && get(c, p) == Some(Entry::Text(Seq::<int>::empty()))));
        assert(rel_at(c, v, f, p) || (get(v, p) is None && get(c, p) == Some(Entry::Text(Seq::<int>::empty()))));
    }
}

/// Any number of consecutive messages: the cache never panics on a delta and stays within `drift` of the CRDT.
pub proof fn message_sequence(c: View, v: View, f: View, ps: Seq<Patch>)
    requires drift(c, v), replay(v, ps) == Some(f),
    ensures drift(fold_cache(c, f, ps), f),
{
    drift_rel2(c, v, f);
    replay_preserves2(c, v, f, ps);
}

// ======================= git running =======================
// With git running, write_file only records the path in deferred_writes (daemon.rs write_file), so the
// disk is untouched. Every path the message touched (`done`) is a superset of what the non-git run
// would write; all other unowned non-excluded paths already have disk == cache.
pub proof fn git_running_correct(k: K, own0: Set<(nat, nat)>, disk0: View, ps: Seq<Patch>)
    requires pre(k, own0, disk0), replay(k.c0, ps) == Some(k.f),
    ensures ({
        let dn = fold_d(k, init_d(k, own0, disk0), ps);
        forall|p: Path| #![trigger get(disk0, p)]
            (!owned_any(own0, p) && !(k.excl)(p) && !dn.done.contains(p)) ==> get(disk0, p) == get(dn.cache, p)
    }),
{
    init_inv(k, own0, disk0);
    run(k, init_d(k, own0, disk0), ps);
    let dn = fold_d(k, init_d(k, own0, disk0), ps);
    assert forall|p: Path| #![trigger get(disk0, p)]
        (!owned_any(own0, p) && !(k.excl)(p) && !dn.done.contains(p)) implies get(disk0, p) == get(dn.cache, p) by {
        assert(get(dn.view, p) == get(k.c0, p));
        assert(get(dn.view, p) == get(k.f, p));
        assert(get(dn.cache, p) == get(k.f, p));
    }
}

// ======================= chaining document.rs and daemon.rs =======================
/// `init_d` assumes the cache right after receive_sync_message_log_patches is exactly `f`. This is that
/// step: starting from cache == CRDT (c0), the per-patch cache updates produce `f` (so the daemon
/// theorem's initial state is the real one, not a free assumption).
pub proof fn init_cache_justified(k: K, ps: Seq<Patch>)
    requires replay(k.c0, ps) == Some(k.f),
    ensures forall|p: Path| #![trigger get(fold_cache(k.c0, k.f, ps), p)] get(fold_cache(k.c0, k.f, ps), p) == get(k.f, p),
{
    assert forall|p: Path| #[trigger] rel_at(k.c0, k.c0, k.f, p) by {}
    replay_preserves(k.c0, k.c0, k.f, ps);
}

/// Whole pipeline for one message: document.rs cache update, then the daemon effect loop.
pub proof fn pipeline_correct(k: K, own0: Set<(nat, nat)>, disk0: View, ps: Seq<Patch>)
    requires pre(k, own0, disk0), replay(k.c0, ps) == Some(k.f),
    ensures
        init_d(k, own0, disk0).cache == k.f,
        forall|p: Path| #![trigger get(fold_cache(k.c0, k.f, ps), p)] get(fold_cache(k.c0, k.f, ps), p) == get(init_d(k, own0, disk0).cache, p),
        ({
            let dn = fold_d(k, init_d(k, own0, disk0), ps);
            forall|p: Path| #![trigger get(fin_write(k, dn), p)]
                (!owned_any(dn.own, p) && !(k.excl)(p)) ==> get(fin_write(k, dn), p) == get(dn.cache, p)
        }),
{
    init_cache_justified(k, ps);
    receive_sync_message_correct(k, own0, disk0, ps);
}

}
}
// (authored by agents) tv3 item 5: boundary's ASSUMED patch semantics (bnd::step_view / bnd::replay)
// follow from the trusted Automerge patch contract of ../automerge_proof/patch_fidelity.rs (am::am_contract),
// for every file key, plus one shape condition (`shape`) that am_contract does not state.
mod lnk {
use vstd::prelude::*;
use crate::am;
use crate::bnd;
verus! {

// text unit: boundary uses abstract ints; the char -> int coding is arbitrary
pub uninterp spec fn ci(c: char) -> int;
pub open spec fn mp(s: Seq<char>) -> Seq<int> { s.map_values(|c: char| ci(c)) }
pub open spec fn mb(b: Seq<u8>) -> Seq<int> { b.map_values(|x: u8| x as int) }

// types.rs PatchEffect::from_patch shapes: PutMap Text -> PutText, Bytes -> PutBytes, any other value or
// DeleteMap -> removal, Conflict -> Conflict (replaced_text_objects_as_puts already applied by am::convert)
pub open spec fn tr(p: am::P) -> bnd::Patch {
    let k = p.key as nat;
    match p.act {
        am::Act::PutText(_) => bnd::Patch::PutText(k),
        am::Act::PutBytes(b) => bnd::Patch::PutBytes(k, mb(b)),
        am::Act::PutOther | am::Act::DelMap => bnd::Patch::Delete(k),
        am::Act::Conflict => bnd::Patch::Conflict(k),
        am::Act::Ed(am::Edit::Splice(i, v)) => bnd::Patch::Splice(k, i as int, mp(v)),
        am::Act::Ed(am::Edit::Del(i, n)) => bnd::Patch::DelSeq(k, i as int, n as int),
    }
}
pub open spec fn trs(ps: Seq<am::P>, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val) -> Seq<bnd::Patch> {
    ps.map_values(|p: am::P| tr(am::convert(p, be, af)))
}
pub open spec fn ent(v: am::Val) -> Option<bnd::Entry> {
    match v {
        am::Val::Text(_, t) => Some(bnd::Entry::Text(mp(t))),
        am::Val::Bytes(b) => Some(bnd::Entry::Bytes(mb(b))),
        am::Val::Absent => None,
    }
}

// step_view projected to one key
pub open spec fn kstep(e: Option<bnd::Entry>, pt: bnd::Patch, k: nat) -> Option<Option<bnd::Entry>> {
    if bnd::tpath(pt) != k { Some(e) } else {
        match pt {
            bnd::Patch::PutText(_) => Some(Some(bnd::Entry::Text(Seq::empty()))),
            bnd::Patch::PutBytes(_, b) => Some(Some(bnd::Entry::Bytes(b))),
            bnd::Patch::Delete(_) => Some(None),
            bnd::Patch::Conflict(_) => Some(e),
            bnd::Patch::Splice(_, i, s) => match e {
                Some(bnd::Entry::Text(t)) => if bnd::rep_ok(t, i, 0) { Some(Some(bnd::Entry::Text(bnd::rep(t, i, 0, s)))) } else { None },
                _ => None },
            bnd::Patch::DelSeq(_, i, n) => match e {
                Some(bnd::Entry::Text(t)) => if bnd::rep_ok(t, i, n) { Some(Some(bnd::Entry::Text(bnd::rep(t, i, n, Seq::empty())))) } else { None },
                _ => None },
        }
    }
}
pub open spec fn kfold(e: Option<bnd::Entry>, ps: Seq<bnd::Patch>, k: nat) -> Option<Option<bnd::Entry>> decreases ps.len() {
    if ps.len() == 0 { Some(e) } else {
        match kfold(e, ps.drop_last(), k) { Some(e1) => kstep(e1, ps.last(), k), None => None }
    }
}

proof fn lemma_replay_snoc(v: bnd::View, ps: Seq<bnd::Patch>, x: bnd::Patch)
    ensures bnd::replay(v, ps.push(x)) == (match bnd::replay(v, ps) { Some(w) => bnd::step_view(w, x), None => None }),
    decreases ps.len(),
{
    reveal_with_fuel(bnd::replay, 2);
    if ps.len() == 0 {
        assert(ps.push(x).drop_first() =~= Seq::<bnd::Patch>::empty());
        assert(ps.push(x)[0] == x);
    } else {
        assert(ps.push(x).drop_first() =~= ps.drop_first().push(x));
        assert(ps.push(x)[0] == ps[0]);
        match bnd::step_view(v, ps[0]) { Some(v1) => lemma_replay_snoc(v1, ps.drop_first(), x), None => {} }
    }
}

proof fn lemma_step_proj(w: bnd::View, x: bnd::Patch)
    requires kstep(bnd::get(w, bnd::tpath(x)), x, bnd::tpath(x)) is Some,
    ensures bnd::step_view(w, x) is Some,
        forall|k: nat| #[trigger] bnd::get(bnd::step_view(w, x)->Some_0, k) == kstep(bnd::get(w, k), x, k)->Some_0,
{
}

proof fn lemma_proj(v: bnd::View, ps: Seq<bnd::Patch>)
    requires forall|k: nat| #[trigger] kfold(bnd::get(v, k), ps, k) is Some,
    ensures bnd::replay(v, ps) is Some,
        forall|k: nat| #[trigger] bnd::get(bnd::replay(v, ps)->Some_0, k) == kfold(bnd::get(v, k), ps, k)->Some_0,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let a = ps.drop_last();
        let x = ps.last();
        assert forall|k: nat| #[trigger] kfold(bnd::get(v, k), a, k) is Some by { assert(kfold(bnd::get(v, k), ps, k) is Some); }
        lemma_proj(v, a);
        let w = bnd::replay(v, a)->Some_0;
        assert(kfold(bnd::get(v, bnd::tpath(x)), ps, bnd::tpath(x)) is Some);
        lemma_step_proj(w, x);
        assert(ps =~= a.push(x));
        lemma_replay_snoc(v, a, x);
        assert forall|k: nat| #[trigger] bnd::get(bnd::replay(v, ps)->Some_0, k) == kfold(bnd::get(v, k), ps, k)->Some_0 by {
            assert(kfold(bnd::get(v, k), ps, k) is Some);
        }
    }
}

proof fn lemma_kfold_append(e: Option<bnd::Entry>, a: Seq<bnd::Patch>, b: Seq<bnd::Patch>, k: nat)
    ensures kfold(e, a + b, k) == (match kfold(e, a, k) { Some(e1) => kfold(e1, b, k), None => None }),
    decreases b.len(),
{
    if b.len() == 0 { assert(a + b =~= a); } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_kfold_append(e, a, b.drop_last(), k);
    }
}

// last map action on key k that is not a kept Conflict (after replaced_text_objects_as_puts)
pub open spec fn lastmap(ps: Seq<am::P>, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val) -> Option<am::Act> decreases ps.len() {
    if ps.len() == 0 { None } else {
        let c = am::convert(ps.last(), be, af);
        if c.key == k && !(c.act is Conflict) { Some(c.act) } else { lastmap(ps.drop_last(), k, be, af) }
    }
}
pub open spec fn eff(a: am::Act) -> Option<bnd::Entry> {
    match a {
        am::Act::PutText(_) => Some(bnd::Entry::Text(Seq::empty())),
        am::Act::PutBytes(b) => Some(bnd::Entry::Bytes(mb(b))),
        _ => None,
    }
}
proof fn lemma_maps(e: Option<bnd::Entry>, ps: Seq<am::P>, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val)
    requires k >= 0, forall|i: int| 0 <= i < ps.len() ==> am::is_map(#[trigger] ps[i].act) && ps[i].key >= 0,
    ensures kfold(e, trs(ps, be, af), k as nat) == Some(match lastmap(ps, k, be, af) { Some(a) => eff(a), None => e }),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let a = ps.drop_last();
        assert(trs(ps, be, af).drop_last() =~= trs(a, be, af));
        assert(trs(ps, be, af).last() == tr(am::convert(ps.last(), be, af)));
        assert(ps.last() == ps[ps.len() - 1]);
        lemma_maps(e, a, k, be, af);
    }
}
proof fn lemma_texts(s: Seq<char>, ps: Seq<am::P>, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val)
    requires k >= 0, forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i].act) is Ed && ps[i].key >= 0,
    ensures kfold(Some(bnd::Entry::Text(mp(s))), trs(ps, be, af), k as nat) ==
        (match am::fold(s, am::edits_of(ps, k)) { Some(t) => Some(Some(bnd::Entry::Text(mp(t)))), None => None }),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let a = ps.drop_last();
        let p = ps.last();
        assert(p == ps[ps.len() - 1]);
        assert(trs(ps, be, af).drop_last() =~= trs(a, be, af));
        assert(trs(ps, be, af).last() == tr(am::convert(p, be, af)));
        assert(am::convert(p, be, af) == p);
        lemma_texts(s, a, k, be, af);
        if p.key == k {
            assert(am::edits_of(ps, k).drop_last() =~= am::edits_of(a, k));
            match am::fold(s, am::edits_of(a, k)) {
                Some(t) => {
                    match p.act {
                        am::Act::Ed(am::Edit::Splice(i, v)) => {
                            if i <= t.len() {
                                assert(bnd::rep(mp(t), i as int, 0, mp(v)) =~=
                                    mp(t.subrange(0, i as int) + v + t.subrange(i as int, t.len() as int)));
                            }
                        }
                        am::Act::Ed(am::Edit::Del(i, n)) => {
                            if i + n <= t.len() {
                                assert(bnd::rep(mp(t), i as int, n as int, Seq::empty()) =~=
                                    mp(t.subrange(0, i as int) + t.subrange((i + n) as int, t.len() as int)));
                            }
                        }
                        _ => {}
                    }
                }
                None => {}
            }
        }
    }
}
proof fn lemma_no_edits(e: Option<bnd::Entry>, ps: Seq<am::P>, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val)
    requires k >= 0, am::edits_of(ps, k).len() == 0,
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i].act) is Ed && ps[i].key >= 0,
    ensures kfold(e, trs(ps, be, af), k as nat) == Some(e),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let a = ps.drop_last();
        let p = ps.last();
        assert(p == ps[ps.len() - 1]);
        assert(trs(ps, be, af).drop_last() =~= trs(a, be, af));
        assert(am::convert(p, be, af) == p);
        if p.key == k { assert(am::edits_of(ps, k).len() == am::edits_of(a, k).len() + 1); }
        lemma_no_edits(e, a, k, be, af);
    }
}
// without a final text, convert leaves key k alone, so lastmap is am's lnc
proof fn lemma_lastmap_lnc(ps: Seq<am::P>, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val)
    requires !(af(k) is Text), forall|i: int| 0 <= i < ps.len() ==> am::is_map(#[trigger] ps[i].act),
    ensures lastmap(ps, k, be, af) == am::lnc(ps, k),
    decreases ps.len(),
{
    if ps.len() > 0 { assert(ps.last() == ps[ps.len() - 1]); lemma_lastmap_lnc(ps.drop_last(), k, be, af); }
}
// with no reset and no PutBytes on k, lastmap is None
proof fn lemma_lastmap_none(ps: Seq<am::P>, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val)
    requires forall|i: int| 0 <= i < ps.len() ==> am::is_map(#[trigger] ps[i].act),
        forall|i: int| 0 <= i < ps.len() ==> !am::resets(#[trigger] ps[i], k, be, af),
        forall|i: int| 0 <= i < ps.len() && #[trigger] ps[i].key == k ==> !(ps[i].act is PutBytes),
    ensures lastmap(ps, k, be, af) is None,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let a = ps.drop_last();
        assert(ps.last() == ps[ps.len() - 1]);
        assert(!am::resets(ps[ps.len() - 1], k, be, af));
        assert forall|i: int| 0 <= i < a.len() implies !am::resets(#[trigger] a[i], k, be, af) by { assert(a[i] == ps[i]); }
        assert forall|i: int| 0 <= i < a.len() && #[trigger] a[i].key == k implies !(a[i].act is PutBytes) by { assert(a[i] == ps[i]); }
        assert forall|i: int| 0 <= i < a.len() implies am::is_map(#[trigger] a[i].act) by { assert(a[i] == ps[i]); }
        lemma_lastmap_none(a, k, be, af);
    }
}

/// NOT in am_contract (so an added trust item): on a key whose final value is text, if the message resets
/// the text object, the last such map action is the PutMap of a text object (no later delete/other value);
/// a key that ends absent does not end with a text PutMap. Both are what Automerge's patch log does for one
/// visible object per key (PATCH_DESIGN.md); boundary's step_view needs them, TeamTypeV's cache fold does not
/// (it reads the final document).
pub open spec fn shape(maps: Seq<am::P>, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val) -> bool {
    &&& (af(k) is Text && (exists|i: int| 0 <= i < maps.len() && #[trigger] am::resets(maps[i], k, be, af)))
            ==> (lastmap(maps, k, be, af) is Some && lastmap(maps, k, be, af)->Some_0 is PutText)
    &&& af(k) is Absent ==> !(am::lnc(maps, k) is Some && am::lnc(maps, k)->Some_0 is PutText)
}

proof fn per_key(ps: Seq<am::P>, m: int, k: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val)
    requires k >= 0, am::am_contract(ps, m, k, be, af), shape(ps.subrange(0, m), k, be, af),
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).key >= 0,
    ensures kfold(ent(be(k)), trs(ps, be, af), k as nat) == Some(ent(af(k))),
{
    let maps = ps.subrange(0, m);
    let texts = ps.subrange(m, ps.len() as int);
    assert(ps =~= maps + texts);
    assert(trs(ps, be, af) =~= trs(maps, be, af) + trs(texts, be, af));
    lemma_kfold_append(ent(be(k)), trs(maps, be, af), trs(texts, be, af), k as nat);
    assert forall|i: int| 0 <= i < maps.len() implies am::is_map(#[trigger] maps[i].act) && maps[i].key >= 0 by { assert(maps[i] == ps[i]); }
    assert forall|i: int| 0 <= i < texts.len() implies (#[trigger] texts[i].act) is Ed && texts[i].key >= 0 by { assert(texts[i] == ps[m + i]); }
    lemma_maps(ent(be(k)), maps, k, be, af);
    let es = am::edits_of(texts, k);
    match af(k) {
        am::Val::Text(o, t) => {
            if exists|i: int| 0 <= i < m && #[trigger] am::resets(ps[i], k, be, af) {
                let i = choose|i: int| 0 <= i < m && #[trigger] am::resets(ps[i], k, be, af);
                assert(maps[i] == ps[i]);
                assert(Seq::<int>::empty() =~= mp(Seq::<char>::empty()));
                lemma_texts(Seq::<char>::empty(), texts, k, be, af);
            } else {
                assert forall|i: int| 0 <= i < maps.len() implies !am::resets(#[trigger] maps[i], k, be, af) by { assert(maps[i] == ps[i]); }
                assert forall|i: int| 0 <= i < maps.len() && #[trigger] maps[i].key == k implies !(maps[i].act is PutBytes) by { assert(maps[i] == ps[i]); assert(ps[i].key == k); }
                lemma_lastmap_none(maps, k, be, af);
                lemma_texts(be(k)->Text_1, texts, k, be, af);
            }
        }
        _ => {
            lemma_lastmap_lnc(maps, k, be, af);
            let mid = match lastmap(maps, k, be, af) { Some(a) => eff(a), None => ent(be(k)) };
            lemma_no_edits(mid, texts, k, be, af);
        }
    }
}

/// Main link: if every file key satisfies am_contract (same map/text split m) and `shape`, the boundary
/// assumption `replay(c0, patches) == Some(f)` holds for the translated, converted patch sequence.
pub proof fn contract_gives_replay(ps: Seq<am::P>, m: int, be: spec_fn(int) -> am::Val, af: spec_fn(int) -> am::Val,
    c0: bnd::View, f: bnd::View)
    requires
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).key >= 0,
        forall|k: int| k >= 0 ==> #[trigger] am::am_contract(ps, m, k, be, af) && shape(ps.subrange(0, m), k, be, af),
        forall|k: nat| #[trigger] bnd::get(c0, k) == ent(be(k as int)),
        forall|k: nat| #[trigger] bnd::get(f, k) == ent(af(k as int)),
    ensures bnd::replay(c0, trs(ps, be, af)) == Some(f),
{
    let qs = trs(ps, be, af);
    assert forall|k: nat| #[trigger] kfold(bnd::get(c0, k), qs, k) is Some && kfold(bnd::get(c0, k), qs, k)->Some_0 == bnd::get(f, k) by {
        assert(am::am_contract(ps, m, k as int, be, af));
        per_key(ps, m, k as int, be, af);
    }
    lemma_proj(c0, qs);
    let w = bnd::replay(c0, qs)->Some_0;
    assert forall|k: nat| #[trigger] bnd::get(w, k) == bnd::get(f, k) by { assert(kfold(bnd::get(c0, k), qs, k) is Some); }
    assert(w =~= f) by {
        assert forall|k: nat| w.dom().contains(k) == f.dom().contains(k) by { assert(bnd::get(w, k) == bnd::get(f, k)); }
        assert forall|k: nat| w.dom().contains(k) implies w[k] == f[k] by { assert(bnd::get(w, k) == bnd::get(f, k)); }
    }
}
}
}

fn main() {}
