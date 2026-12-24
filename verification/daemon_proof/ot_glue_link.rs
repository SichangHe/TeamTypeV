// (authored by agents) Discharges what `crates/teamtype/src/ot_core.rs` trusts about its
// operation type: the `OtOp` contract (`fits_in`, `apply`, `transform`, `copy`) and `axiom_tp1`, for the
// real glue `impl OtOp for OperationSeq` and `OTServer::force_apply` of `crates/teamtype/src/ot.rs`.
// Exec bodies are the source bodies on top of tp1_id.rs (source-derived copy of
// operational-transform 0.6.1); each rewritten line keeps the original as a `// src:` comment.
// Interpretation of ot_core.rs's uninterpreted functions: an abstract op is an `OperationSeq` x,
// fits(o, d) = `fits_s(x.v(), d)`, ap(d, o) = `ap_s(d, x.v())`, (tr_my, tr_their) = `transform`.
// Not mechanical across files: ot_core.rs's `int` ops are not replaced by `OperationSeq`, and
// that `transform`'s result is the same for every ghost text `d` rests on ghost erasure.
// `.clone()` is `clone_seq` of tp1_id.rs, not corr-checked.
// TP1 alone allows a merge that deletes everything, as both sides then agree. So `transform` and
// `tp1_glue` also state that what either side typed is kept.
use vstd::prelude::*;
#[path = "len_link.rs"]
mod len_link;
use len_link::tp1_id::*;
use len_link::{ap_s, lemma_ap_front, lemma_ap_len, lemma_ap_pad};

verus! {

// ot_core.rs `fits`: the op's base length is at most the text's length
pub open spec fn fits_s(p: Seq<SOp>, d: Seq<char>) -> bool { cons(p) <= d.len() }

// `a` is part of `b`, its characters in the same order (others may stand between them)
pub open spec fn is_in(a: Seq<char>, b: Seq<char>) -> bool
    decreases b.len(),
{
    a.len() == 0 || (b.len() > 0 && (is_in(a, b.drop_last())
        || (a.last() == b.last() && is_in(a.drop_last(), b.drop_last()))))
}

proof fn lemma_is_in_more(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    requires is_in(a, b),
    ensures is_in(a, b + c), is_in(a + c, b + c),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(b + c =~= b);
        assert(a + c =~= a);
    } else {
        lemma_is_in_more(a, b, c.drop_last());
        assert((b + c).drop_last() =~= b + c.drop_last());
        assert((a + c).drop_last() =~= a + c.drop_last());
        assert((a + c).last() == (b + c).last());
    }
}

// what an op inserts is in its result
proof fn lemma_typed_is_in(t: Seq<char>, p: Seq<SOp>)
    ensures is_in(itx(p), sem(t, p)),
    decreases p.len(),
{
    if p.len() > 0 {
        let c = cons(p.drop_last()) as int;
        let (a, b, x) = (itx(p.drop_last()), sem(t.take(c), p.drop_last()), sem1(t.skip(c), p.last()));
        lemma_typed_is_in(t.take(c), p.drop_last());
        lemma_is_in_more(a, b, x);
        if !(p.last() is I) { assert(a + itx_of(p.last()) =~= a); }
    }
}

proof fn lemma_typed_is_in_ap(d: Seq<char>, p: Seq<SOp>)
    ensures is_in(itx(p), ap_s(d, p)),
{
    let c = cons(p) as int;
    lemma_typed_is_in(d.take(c), p);
    lemma_is_in_more(itx(p), sem(d.take(c), p), d.skip(c));
}

// corr: crates/teamtype/src/ot.rs :: OperationSeq::copy
pub fn copy(o: &OperationSeq) -> (r: OperationSeq)
    ensures r.v() == o.v(), r.base_len == o.base_len, r.target_len == o.target_len,
{
    // src: `self.clone()`
    o.clone_seq()
}
// corr-end

// corr: crates/teamtype/src/ot.rs :: OperationSeq::fits_in
pub fn fits_in(d: &str, o: &OperationSeq) -> (r: bool)
    requires o.wf(),
    ensures r == fits_s(o.v(), d@),
{
    // src: `o.base_len() <= d.chars().count()`
    o.base_len <= num_chars(d)
}
// corr-end

// corr: crates/teamtype/src/ot.rs :: OTServer::force_apply
pub fn force_apply(document: &str, mut op_seq: OperationSeq) -> (r: String)
    requires
        op_seq.wf(), fits_s(op_seq.v(), document@),
        document@.len() + op_seq.target_len <= MAXL,
    ensures r@ == ap_s(document@, op_seq.v()),
{
    let ghost p = op_seq.v();
    // src: `let doc_chars = document.chars().count();`
    let doc_chars = num_chars(document);
    // src: `op_seq.base_len()`, twice
    if op_seq.base_len < doc_chars {
        op_seq.retain((doc_chars - op_seq.base_len) as u64);
    }
    proof {
        assert(document@.take(document@.len() as int) =~= document@);
        if cons(p) == document@.len() {
            assert(document@.skip(document@.len() as int) =~= Seq::<char>::empty());
            assert(ap_s(document@, p) =~= sem(document@, p));
        }
    }
    // src: `op_seq.apply(document).unwrap_or_else(|_| { panic!(..) })`
    match op_seq.apply(document) { Ok(t) => t, Err(_) => unreachable_panic() }
}
// corr-end

// corr: crates/teamtype/src/ot.rs :: OperationSeq::apply
pub fn apply(d: &str, o: &OperationSeq) -> (r: String)
    requires o.wf(), fits_s(o.v(), d@), d@.len() + o.target_len <= MAXL,
    ensures r@ == ap_s(d@, o.v()),
{
    // src: `OTServer::force_apply(d, o.clone())`
    force_apply(d, o.clone_seq())
}
// corr-end

// The only signature change is the erased ghost argument `d`: any text both ops fit.
// corr: crates/teamtype/src/ot.rs :: OperationSeq::transform
pub fn transform(my_op_seq: &OperationSeq, their_op_seq: &OperationSeq, Ghost(d): Ghost<Seq<char>>) -> (r: (OperationSeq, OperationSeq))
    requires
        my_op_seq.wf(), their_op_seq.wf(),
        fits_s(my_op_seq.v(), d), fits_s(their_op_seq.v(), d),
        d.len() + my_op_seq.target_len + their_op_seq.target_len <= L,
    ensures
        r.0.wf(), r.1.wf(),
        // ot_core.rs `axiom_tp1`, with r.0 = tr_my and r.1 = tr_their
        ap_s(ap_s(d, my_op_seq.v()), r.1.v()) == ap_s(ap_s(d, their_op_seq.v()), r.0.v()),
        fits_s(r.1.v(), ap_s(d, my_op_seq.v())),
        fits_s(r.0.v(), ap_s(d, their_op_seq.v())),
        r.0.target_len == r.1.target_len,
        r.0.target_len <= 2 * d.len() + my_op_seq.target_len + their_op_seq.target_len,
        // the transformed ops insert what the original ones did ...
        itx(r.0.v()) == itx(my_op_seq.v()),
        itx(r.1.v()) == itx(their_op_seq.v()),
        // ... and delete no more than they did
        ap_s(d, my_op_seq.v()).len() + ap_s(d, their_op_seq.v()).len()
            <= ap_s(ap_s(d, my_op_seq.v()), r.1.v()).len() + d.len(),
{
    let ghost m = my_op_seq.v();
    let ghost t = their_op_seq.v();
    // src: `let mut my_op_seq = my_op_seq.clone();` and the same for `their_op_seq`
    let mut my_op_seq = my_op_seq.clone_seq();
    let mut their_op_seq = their_op_seq.clone_seq();
    let ghost c: nat = if cons(m) < cons(t) { cons(t) } else { cons(m) };
    let ghost dc = d.take(c as int);
    // src: `.base_len()` for each `.base_len` below
    if my_op_seq.base_len < their_op_seq.base_len {
        let diff = their_op_seq.base_len - my_op_seq.base_len;
        my_op_seq.retain(diff as u64);
        proof {
            assert(dc.take(c as int) =~= dc);
            assert(sem(dc, t) + dc.skip(c as int) =~= sem(dc, t));
        }
    } else {
        let diff = my_op_seq.base_len - their_op_seq.base_len;
        their_op_seq.retain(diff as u64);
        proof {
            assert(dc.take(c as int) =~= dc);
            assert(sem(dc, m) + dc.skip(c as int) =~= sem(dc, m));
        }
    }
    let ghost m2 = my_op_seq.v();
    let ghost t2 = their_op_seq.v();
    // src: `my_op_seq.transform(&their_op_seq).unwrap_or_else(|_| { panic!(..) })`
    let r = match my_op_seq.transform(&their_op_seq, Ghost(dc)) { Ok(p) => p, Err(_) => unreachable_panic() };
    proof {
        let tail = d.skip(c as int);
        lemma_ap_pad(d, m, m2, c);
        lemma_ap_pad(d, t, t2, c);
        lemma_len(dc, m2);
        lemma_len(dc, t2);
        lemma_ap_front(sem(dc, m2), tail, r.1.v());
        lemma_ap_front(sem(dc, t2), tail, r.0.v());
        lemma_len(sem(dc, m2), r.1.v());
    }
    r
}
// corr-end

/// The equality the test `tp1_axiom_holds_for_fitting_ops` of ot.rs asserts, for all well-formed
/// fitting ops within the length bound: both sides of TP1 run through the glue without a panic
/// and give equal texts. (The test's fit assertions are `transform`'s ensures.)
/// Nothing typed is lost: all that `m` inserts is in the result, in order, and so is all that `t`
/// inserts. The length bound says that adjusting made neither edit delete more: without it, one
/// copy could stand for the same word typed by both.
pub fn tp1_glue(m: &OperationSeq, t: &OperationSeq, doc: &str) -> (r: (String, String))
    requires
        m.wf(), t.wf(), fits_s(m.v(), doc@), fits_s(t.v(), doc@),
        doc@.len() + m.target_len + t.target_len <= L,
    ensures
        r.0@ == r.1@,
        is_in(itx(m.v()), r.0@),
        is_in(itx(t.v()), r.0@),
        ap_s(doc@, m.v()).len() + ap_s(doc@, t.v()).len() <= r.0@.len() + doc@.len(),
{
    let (m2, t2) = transform(m, t, Ghost(doc@));
    proof {
        lemma_ap_len(doc@, m.v());
        lemma_ap_len(doc@, t.v());
        lemma_typed_is_in_ap(ap_s(doc@, m.v()), t2.v());
        lemma_typed_is_in_ap(ap_s(doc@, t.v()), m2.v());
    }
    let after_m = apply(doc, m);
    let after_t = apply(doc, t);
    (apply(after_m.as_str(), &t2), apply(after_t.as_str(), &m2))
}

} // verus!
fn main() {}
