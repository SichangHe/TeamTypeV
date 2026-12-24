// (authored by agents) tv3: discharges the trusted OT facts of ../concurrency/teamtype_concurrency.rs
// (`axiom_ap_len`, `axiom_pad_len`, `axiom_tr_len`, and `axiom_tp1`, `axiom_pad` with their fit
// conditions) from verified code of tp1_id.rs (source-derived copy of operational-transform 0.6.1). Interpretation: an abstract op o is an `OperationSeq` x with
// base_len_of(o) = x.base_len, tgt_len_of(o) = x.target_len, ap = `apply` keeping the unread tail
// (force_apply), pad(o, n) = x after `x.retain(n)`, (tr_my, tr_their) = `x.transform(y)`.
// Not mechanical across files: conc.rs's `int` ops are not replaced by `OperationSeq`.
use vstd::prelude::*;
pub mod tp1_id;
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
        &&& cons(my.v()) == prod(t.v())
        &&& cons(their.v()) == prod(m.v())
        &&& prod(my.v()) == prod(their.v())
    }),
{
    match m.transform(t, Ghost(doc)) {
        Ok(p) => p,
        Err(_) => { proof { assert(false); } unreachable_panic() }
    }
}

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

// axiom_pad: from `retain`'s verified ensures (extra hypotheses: wf, no overflow)
pub fn pad_ap(x: &mut OperationSeq, n: u64, Ghost(d): Ghost<Seq<char>>)
    requires old(x).wf(), cons(old(x).v()) + n <= d.len(), d.len() <= MAXL, old(x).target_len + n <= MAXL,
    ensures final(x).wf(), ap_s(d, final(x).v()) == ap_s(d, old(x).v()),
{
    let ghost p = x.v();
    x.retain(n);
    proof { lemma_ap_pad(d, p, x.v(), cons(p) + n as nat); }
}

// axiom_tp1: from `transform`'s verified ensures (extra hypotheses: wf, no overflow)
pub fn tr_tp1(m: &OperationSeq, t: &OperationSeq, Ghost(d): Ghost<Seq<char>>) -> (r: (OperationSeq, OperationSeq))
    requires m.wf(), t.wf(), m.target_len + t.target_len <= MAXL,
        m.base_len == t.base_len, m.base_len <= d.len(),
    ensures ({
        let (my, their) = r;
        ap_s(ap_s(d, m.v()), their.v()) == ap_s(ap_s(d, t.v()), my.v())
    }),
{
    let ghost dc = d.take(m.base_len as int);
    let r = match m.transform(t, Ghost(dc)) {
        Ok(p) => p,
        Err(_) => { proof { assert(false); } unreachable_panic() }
    };
    proof {
        lemma_len(dc, m.v());
        lemma_len(dc, t.v());
        lemma_ap_front(sem(dc, m.v()), d.skip(m.base_len as int), r.1.v());
        lemma_ap_front(sem(dc, t.v()), d.skip(m.base_len as int), r.0.v());
    }
    r
}

} // verus!
fn main() {}
