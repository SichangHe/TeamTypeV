// (authored by agents) Verus proof that no length-related failure (a panic in the daemon) occurs when
// the daemon feeds operations to the CRDT and to the editors' OT servers: every operation fits the
// text it is applied to. The length facts and the fit part of the invariant are in conc.rs.
use vstd::prelude::*;
#[path = "../concurrency/teamtype_concurrency.rs"]
mod conc;
use conc::*;

verus! {

// What the daemon relies on: the op it takes from an editor's edit, transformed over everything the
// editor had not seen, fits the daemon's current text (= the CRDT text), so the CRDT's
// `apply_delta_to_doc` and every other owner's `apply_crdt_change` cannot fail on length.
pub proof fn theorem_edit_out_fits(w: W)
    requires inv(w), w.up.len() > 0,
    ensures fits(w.srv.cur, conc_edit_out(w)),
{
    let u = w.up[0];
    assert(up_ops(w.up)[0] == u.op);
    lemma_srv_edit_wf(w.srv, u.rev, u.op);
}

// the op `edit_out` of daemon_proof.rs (restated here to keep this file independent)
pub open spec fn conc_edit_out(w: W) -> int {
    let u = w.up[0];
    let k = (u.rev - confirmed(w.srv)) as int;
    tt(u.op, w.srv.q.subrange(k, w.srv.q.len() as int)).0
}

// ---------- connection to ../boundary_proof ----------
// A sync message's text patches are `Splice(i, s)` / `DelSeq(i, n)` with `rep_ok(t, i, n)`
// (0 <= i, 0 <= n, i + n <= |t|) in boundary.rs's `step_view`; `replay(..) == Some(..)` there is the
// trusted fact that Automerge's patches replay on the previous visible text. The TextDelta the
// daemon builds from such a patch is retain(i) then delete(n) / insert(s): base length i + n.
// Hence a replayed patch fits the text it applies to.
pub open spec fn rep_ok(t: Seq<int>, i: int, n: int) -> bool { 0 <= i && 0 <= n && i + n <= t.len() }
pub proof fn lemma_patch_fits(t: Seq<char>, o: int, i: int, n: int)
    requires 0 <= i, 0 <= n, i + n <= t.len(), base_len_of(o) == i + n,
    ensures fits(t, o),
{}

// `merge_disk_content`: `shared = diff(base, current)`, `outside = diff(base, new)`, then
// `shared.transform(&outside)` (`.expect("same base")`) and `TextDelta::from(outside').apply_to(current)`
// (`.expect("fits shared text")`). ASSUMED (dissimilar::diff + conversion): the op of `diff(a, b)` has
// base length |a| and target length |b|.
pub proof fn lemma_merge_no_panic(base: Seq<char>, cur: Seq<char>, new: Seq<char>, sh: int, out: int)
    requires base_len_of(sh) == base.len(), tgt_len_of(sh) == cur.len(),
        base_len_of(out) == base.len(), tgt_len_of(out) == new.len(),
    ensures
        base_len_of(sh) == base_len_of(out),              // transform succeeds
        fits(cur, tr_their(sh, out)),                     // the transformed outside edit applies to `current`
{
    axiom_tr_len(sh, out);
}

} // verus!
fn main() {}
