// (authored by agents) NEGATIVE CONTROL: panic_editor_op_not_required_to_fit; Verus must reject it.
// `lemma_ed_local` of ../../concurrency/teamtype_concurrency.rs, without the condition that the edit fits the buffer.
use vstd::prelude::*;
#[path = "../../concurrency/teamtype_concurrency.rs"]
mod conc;
use conc::*;

verus! {

pub proof fn lemma_ed_local(w: W, o: int)
    requires inv(w),
    ensures inv(ed_local(w, o)),
{
    let w2 = ed_local(w, o);
    let s = w.srv; let e = w.ed; let c = confirmed(s);
    assert(up_ops(w2.up) =~= up_ops(w.up).push(o));
    lemma_fold_snoc(fold(s.lc, s.q.subrange(0, e.rd - c)), up_ops(w.up), o);
    lemma_chain_push(fold(s.lc, s.q.subrange(0, e.rd - c)), up_ops(w.up), o);
    assert forall|i: int| 0 <= i < w2.up.len() implies (#[trigger] w2.up[i]).rev == e.rd by {
        if i < w.up.len() { assert(w2.up[i] == w.up[i]); }
    }
}

} // verus!
fn main() {}
