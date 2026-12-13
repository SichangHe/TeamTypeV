// (authored by agents) agent_keep_link.rs: discharges the three assumed facts of agent_keep.rs
// (`axiom_tr_ins`, `axiom_pad_ins`, `axiom_out_has`) from the verified code of
// ../daemon_proof/tp1_id.rs (source-checked copy of operational-transform 0.6.1, see
// ../correspondence). Interpretation, as in ../daemon_proof/len_link.rs: an abstract op `o` of the
// model is an `OperationSeq` x with insn_m(o) = insn(x.v()), itx_m(o) = itx(x.v()), `ap(d, o)` =
// `force_apply` = `apply` after padding the op with `retain` to the text's length (`ap_s` below),
// `pad(o, n)` = x after `x.retain(n)`, (tr_my, tr_their) = `x.transform(y)`. Not mechanical across
// files. Verify with `verus agent_keep_link.rs --verify-root`.
use vstd::prelude::*;
#[path = "../daemon_proof/tp1_id.rs"]
mod tp1_id;
use tp1_id::*;

verus! {

pub open spec fn has(d: Seq<char>, s: Seq<char>) -> bool {
    exists|i: int| 0 <= i && i + s.len() <= d.len() && #[trigger] d.subrange(i, i + s.len()) =~= s
}

// `force_apply` of an op whose base fits the text: the op on the prefix it reads, then the unread tail
pub open spec fn ap_s(d: Seq<char>, p: Seq<SOp>) -> Seq<char> {
    sem(d.take(cons(p) as int), p) + d.skip(cons(p) as int)
}

// axiom_tr_ins: from `transform`'s verified ensures
pub fn tr_ins(m: &OperationSeq, t: &OperationSeq, Ghost(doc): Ghost<Seq<char>>) -> (r: (OperationSeq, OperationSeq))
    requires m.wf(), t.wf(), m.target_len + t.target_len <= MAXL, doc.len() == m.base_len,
        m.base_len == t.base_len,
    ensures ({
        let (my, their) = r;
        &&& insn(my.v()) <= insn(m.v()) && itx(my.v()) =~= itx(m.v())
        &&& insn(their.v()) <= insn(t.v()) && itx(their.v()) =~= itx(t.v())
    }),
{
    match m.transform(t, Ghost(doc)) {
        Ok(p) => p,
        Err(_) => { proof { assert(false); } unreachable_panic() }
    }
}

// axiom_pad_ins: from `retain`'s verified ensures
pub fn pad_ins(x: &mut OperationSeq, n: u64)
    requires old(x).wf(), old(x).base_len + n <= MAXL, old(x).target_len + n <= MAXL,
    ensures insn(final(x).v()) == insn(old(x).v()), itx(final(x).v()) =~= itx(old(x).v()),
{
    x.retain(n);
}

proof fn lemma_has_ext(x: Seq<char>, y: Seq<char>, s: Seq<char>)
    requires has(x, s),
    ensures has(x + y, s),
{
    let i = choose|i: int| 0 <= i && i + s.len() <= x.len() && #[trigger] x.subrange(i, i + s.len()) =~= s;
    assert((x + y).subrange(i, i + s.len()) =~= x.subrange(i, i + s.len()));
}

proof fn lemma_insn0(p: Seq<SOp>)
    requires insn(p) == 0,
    ensures itx(p).len() == 0,
    decreases p.len(),
{
    if p.len() > 0 { lemma_insn0(p.drop_last()); }
}

// the inserted text of an op with at most one Insert element is one run of the op's output
proof fn lemma_sem_has(t: Seq<char>, p: Seq<SOp>)
    requires t.len() == cons(p), insn(p) <= 1,
    ensures has(sem(t, p), itx(p)),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(itx(p) =~= Seq::<char>::empty());
        assert(sem(t, p).subrange(0, 0) =~= itx(p));
    } else {
        let pd = p.drop_last();
        let c = cons(pd);
        let x = sem(t.take(c as int), pd);
        let l = p.last();
        if l is I {
            lemma_insn0(pd);
            let s = l->I_0;
            assert(itx(p) =~= itx(pd) + s);
            assert(itx(pd) =~= Seq::<char>::empty());
            assert(sem(t, p) =~= x + s);
            assert((x + s).subrange(x.len() as int, (x.len() + s.len()) as int) =~= s);
            assert(itx(p) =~= s);
        } else {
            lemma_sem_has(t.take(c as int), pd);
            assert(itx(p) =~= itx(pd));
            lemma_has_ext(x, sem1(t.skip(c as int), l), itx(pd));
        }
    }
}

// axiom_out_has
pub proof fn out_has(d: Seq<char>, p: Seq<SOp>)
    requires cons(p) <= d.len(), insn(p) <= 1,
    ensures has(ap_s(d, p), itx(p)),
{
    lemma_sem_has(d.take(cons(p) as int), p);
    lemma_has_ext(sem(d.take(cons(p) as int), p), d.skip(cons(p) as int), itx(p));
}

// The real `force_apply` (ot.rs): pad the op with `retain` to the text's length, then `apply`.
// Its output holds the op's inserted text as one run.
pub fn force_apply_has(x: &OperationSeq, s: &str) -> (r: String)
    requires x.wf(), x.base_len <= s@.len(), x.target_len + s@.len() <= MAXL, insn(x.v()) <= 1,
    ensures has(r@, itx(x.v())),
{
    let mut y = x.clone_seq();
    // src: `let doc_chars = document.chars().count();`
    let doc_chars = num_chars(s);
    // src: `if op_seq.base_len() < doc_chars { op_seq.retain((doc_chars - op_seq.base_len()) as u64); }`
    let diff = doc_chars - x.base_len;
    y.retain(diff as u64);
    let r = match y.apply(s) { Ok(t) => t, Err(_) => unreachable_panic() };
    proof {
        out_has(s@, x.v());
        assert(r@ =~= ap_s(s@, x.v()));
    }
    r
}

} // verus!
fn main() {}
