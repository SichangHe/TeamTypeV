// (authored by agents) tv3 negative: swaps which target length the transformed op starts from
// (authored by agents) tv3: discharges the trusted OT length facts of
// ../concurrency/teamtype_concurrency.rs (`axiom_ap_len`,
// `axiom_pad_len`, `axiom_tr_len`) from verified code of tp1_id.rs (source-derived copy of
// operational-transform 0.6.1). Interpretation: an abstract op o is an `OperationSeq` x with
// base_len_of(o) = x.base_len, tgt_len_of(o) = x.target_len, ap = `apply` keeping the unread tail
// (force_apply), pad(o, n) = x after `x.retain(n)`, (tr_my, tr_their) = `x.transform(y)`.
// Not mechanical across files: conc.rs's `int` ops are not replaced by `OperationSeq`.
use vstd::prelude::*;
#[path = "../tp1_id.rs"] mod tp1_id;
use tp1_id::*;

verus! {

// apply of an op whose base fits the text, keeping the unread tail
pub open spec fn ap_s(d: Seq<char>, p: Seq<SOp>) -> Seq<char> {
    sem(d.take(cons(p) as int), p) + d.skip(cons(p) as int)
}

// axiom_ap_len
pub proof fn lemma_ap_len(d: Seq<char>, p: Seq<SOp>)
    requires cons(p) <= d.len(),
    ensures ap_s(d, p).len() == d.len() - cons(p) + prod(p),
{
    lemma_len(d.take(cons(p) as int), p);
}

// axiom_pad_len: the length part of `retain`'s verified ensures
pub fn pad_len(x: &mut OperationSeq, n: u64)
    requires old(x).wf(), old(x).base_len + n <= MAXL, old(x).target_len + n <= MAXL,
    ensures
        final(x).wf(),
        cons(final(x).v()) == cons(old(x).v()) + n,
        prod(final(x).v()) == prod(old(x).v()) + n,
{
    x.retain(n);
}

// axiom_tr_len: from `transform`'s verified ensures (extra hypotheses: wf, no overflow)
pub fn tr_len(m: &OperationSeq, t: &OperationSeq, Ghost(doc): Ghost<Seq<char>>) -> (r: (OperationSeq, OperationSeq))
    requires m.wf(), t.wf(), m.target_len + t.target_len <= MAXL, doc.len() == m.base_len,
        m.base_len == t.base_len,
    ensures ({
        let (my, their) = r;
        &&& cons(my.v()) == prod(m.v())
        &&& cons(their.v()) == prod(m.v())
        &&& prod(my.v()) == prod(their.v())
    }),
{
    match m.transform(t, Ghost(doc)) {
        Ok(p) => p,
        Err(_) => { proof { assert(false); } unreachable_panic() }
    }
}

} // verus!
fn main() {}
