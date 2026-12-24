// (authored by agents) NEGATIVE CONTROL: panic_tt_incoming_op_not_required_to_fit; Verus must reject it.
// `lemma_tt` of ../../concurrency/teamtype_concurrency.rs, without the condition that the incoming op fits.
use vstd::prelude::*;
#[path = "../../concurrency/teamtype_concurrency.rs"]
mod conc;
use conc::*;

verus! {

pub proof fn lemma_tt(d: Seq<char>, o: int, q: Seq<int>)
    requires chain_fits(d, q),
    ensures
        tt(o, q).1.len() == q.len(),
        fold(ap(d, o), tt(o, q).1) == ap(fold(d, q), tt(o, q).0),
        chain_fits(ap(d, o), tt(o, q).1),
        fits(fold(d, q), tt(o, q).0),
    decreases q.len(),
{
    if q.len() > 0 {
        let m = q[0];
        let fm = fix_m(m, o);
        let ft = fix_t(m, o);
        lemma_fix(d, m, o);
        axiom_tp1(d, fm, ft);
        axiom_tr_len(fm, ft);
        axiom_ap_len(d, fm);
        axiom_ap_len(d, ft);
        lemma_tt(ap(d, m), tr_their(fm, ft), q.drop_first());
        let rest = tt(tr_their(fm, ft), q.drop_first()).1;
        assert(seq![tr_my(fm, ft)].add(rest).drop_first() =~= rest);
        assert(seq![tr_my(fm, ft)].add(rest)[0] == tr_my(fm, ft));
    }
}

} // verus!
fn main() {}
