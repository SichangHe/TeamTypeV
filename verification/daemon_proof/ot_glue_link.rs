// (authored by agents) Discharges what `crates/teamtype/src/ot_core.rs` trusts about its
// operation type: the `OtOp` contract (`fits_in`, `apply`, `transform`, `copy`) and `axiom_tp1`, for the
// real glue `impl OtOp for OperationSeq` and `OTServer::force_apply` of `crates/teamtype/src/ot.rs`.
// Exec bodies are the source bodies on top of tp1_id.rs (source-derived copy of
// operational-transform 0.6.1); each rewritten line keeps the original as a `// src:` comment.
// Interpretation of ot_core.rs's uninterpreted functions: an abstract op is an `OperationSeq` x,
// fits(o, d) = `fits_s(x.v(), d)`, ap(d, o) = `ap_s(d, x.v())`, (tr_my, tr_their) = `transform`.
// Not mechanical across files: ot_core.rs's `int` ops are not replaced by `OperationSeq`, and
// that `transform`'s result is the same for every ghost text `d` rests on ghost erasure.
// `.clone()` (also all of `OtOp::copy`) is `clone_seq` of tp1_id.rs, not corr-checked.
use vstd::prelude::*;
#[path = "len_link.rs"]
mod len_link;
use len_link::tp1_id::*;
use len_link::ap_s;

verus! {

// ot_core.rs `fits`: the op's base length is at most the text's length
pub open spec fn fits_s(p: Seq<SOp>, d: Seq<char>) -> bool { cons(p) <= d.len() }

// an op padded to base length c (p2) acts on d like the op itself (p), tail kept
pub proof fn lemma_ap_pad(d: Seq<char>, p: Seq<SOp>, p2: Seq<SOp>, c: nat)
    requires
        cons(p) <= c <= d.len(),
        sem(d.take(c as int), p2) == sem(d.take(c as int).take(cons(p) as int), p) + d.take(c as int).skip(cons(p) as int),
    ensures ap_s(d, p) == sem(d.take(c as int), p2) + d.skip(c as int),
{
    let cp = cons(p) as int;
    assert(d.take(c as int).take(cp) =~= d.take(cp));
    assert(d.take(c as int).skip(cp) + d.skip(c as int) =~= d.skip(cp));
    assert(ap_s(d, p) =~= sem(d.take(c as int), p2) + d.skip(c as int));
}

// applying q to a text whose first cons(q) characters are x
pub proof fn lemma_ap_front(x: Seq<char>, tail: Seq<char>, q: Seq<SOp>)
    requires cons(q) == x.len(),
    ensures ap_s(x + tail, q) == sem(x, q) + tail,
{
    assert((x + tail).take(x.len() as int) =~= x);
    assert((x + tail).skip(x.len() as int) =~= tail);
}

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
    }
    r
}
// corr-end

/// The equality the test `tp1_axiom_holds_for_fitting_ops` of ot.rs asserts, for all well-formed
/// fitting ops within the length bound: both sides of TP1 run through the glue without a panic
/// and give equal texts. (The test's fit assertions are `transform`'s ensures.)
pub fn tp1_glue(m: &OperationSeq, t: &OperationSeq, doc: &str) -> (r: (String, String))
    requires
        m.wf(), t.wf(), fits_s(m.v(), doc@), fits_s(t.v(), doc@),
        doc@.len() + m.target_len + t.target_len <= L,
    ensures r.0@ == r.1@,
{
    let (m2, t2) = transform(m, t, Ghost(doc@));
    proof { len_link::lemma_ap_len(doc@, m.v()); len_link::lemma_ap_len(doc@, t.v()); }
    let after_m = apply(doc, m);
    let after_t = apply(doc, t);
    (apply(after_m.as_str(), &t2), apply(after_t.as_str(), &m2))
}

} // verus!
fn main() {}
