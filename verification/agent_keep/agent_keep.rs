// (authored by agents) Verus proof: an agent edit and concurrent editor edits are both kept by the
// daemon's OT server. See DESIGN.md. Imports the wired model `../daemon_proof/panic_wired.rs`
// (spec + refinement of the real `OTServer` in `crates/teamtype/src/ot.rs`), so verify with
// `verus agent_keep.rs --verify-root`.
//
// Roles. The agent (`teamtypev agent-edit`) is an editor connection of the daemon: it sends ONE edit
// with the daemon revision it has seen (`agent_core::Act::SendEdit`, revision = `state.seen`).
// A concurrent editor edit reaches the same document as a daemon (CRDT) change on this connection's
// `OTServer`, queued in `editor_queue` until the agent confirms it. `apply_editor_operation` then
// rebases the agent's op over that queue (`transform_through_operations`) and applies it to
// `current_content`. By symmetry the same theorem covers the other arrival order: the editor's edit
// is the incoming op of its own connection's `OTServer` and the agent's edit is in its queue.
use vstd::prelude::*;
#[path = "../daemon_proof/panic_wired.rs"]
mod panic_wired;
use panic_wired::*;

verus! {

// ---------------- what an op inserts (ASSUMED here, PROVED in agent_keep_link.rs) ----------------
// `insn_m(o)`: number of Insert elements of the op; `itx_m(o)`: their texts concatenated.
pub uninterp spec fn insn_m(o: int) -> nat;
pub uninterp spec fn itx_m(o: int) -> Seq<char>;

/// `s` occurs in `d` as one contiguous run.
pub open spec fn has(d: Seq<char>, s: Seq<char>) -> bool {
    exists|i: int| 0 <= i && i + s.len() <= d.len() && #[trigger] d.subrange(i, i + s.len()) =~= s
}

// transform keeps each op's inserted text, and never splits an Insert element
// (link: `tr_ins` in agent_keep_link.rs, from the ensures of the real `OperationSeq::transform`)
#[verifier::external_body]
pub proof fn axiom_tr_ins(m: int, t: int)
    requires base_len_of(m) == base_len_of(t),
    ensures
        insn_m(tr_my(m, t)) <= insn_m(m), itx_m(tr_my(m, t)) == itx_m(m),
        insn_m(tr_their(m, t)) <= insn_m(t), itx_m(tr_their(m, t)) == itx_m(t),
{}

// padding with a Retain adds no inserts (link: `pad_ins`, from the ensures of `OperationSeq::retain`)
#[verifier::external_body]
pub proof fn axiom_pad_ins(o: int, n: nat)
    ensures insn_m(pad(o, n)) == insn_m(o), itx_m(pad(o, n)) == itx_m(o),
{}

// an op with at most one Insert element, applied to a text it fits, leaves its inserted text as one
// contiguous run (link: `out_has`, from the semantics `sem` of the real `OperationSeq::apply`)
#[verifier::external_body]
pub proof fn axiom_out_has(d: Seq<char>, o: int)
    requires insn_m(o) <= 1, fits(d, o),
    ensures has(ap(d, o), itx_m(o)),
{}

// ---------------- the rebased ops keep their inserts ----------------
pub proof fn lemma_pad_ok(m: int, t: int)
    ensures
        base_len_of(fix_m(m, t)) == base_len_of(fix_t(m, t)),
        insn_m(fix_m(m, t)) == insn_m(m), itx_m(fix_m(m, t)) == itx_m(m),
        insn_m(fix_t(m, t)) == insn_m(t), itx_m(fix_t(m, t)) == itx_m(t),
{
    if base_len_of(m) < base_len_of(t) {
        axiom_len_pad(m, (base_len_of(t) - base_len_of(m)) as nat);
        axiom_pad_ins(m, (base_len_of(t) - base_len_of(m)) as nat);
    } else {
        axiom_len_pad(t, (base_len_of(m) - base_len_of(t)) as nat);
        axiom_pad_ins(t, (base_len_of(m) - base_len_of(t)) as nat);
    }
}

pub proof fn lemma_tt_ins(o: int, q: Seq<int>)
    ensures
        insn_m(tt(o, q).0) <= insn_m(o), itx_m(tt(o, q).0) == itx_m(o),
        tt(o, q).1.len() == q.len(),
        forall|i: int| 0 <= i < q.len() ==>
            insn_m(#[trigger] tt(o, q).1[i]) <= insn_m(q[i]) && itx_m(tt(o, q).1[i]) == itx_m(q[i]),
    decreases q.len(),
{
    if q.len() > 0 {
        let fm = fix_m(q[0], o);
        let ft = fix_t(q[0], o);
        lemma_pad_ok(q[0], o);
        axiom_tr_ins(fm, ft);
        let o2 = tr_their(fm, ft);
        let df = q.drop_first();
        lemma_tt_ins(o2, df);
        let r = tt(o2, df);
        let full = tt(o, q).1;
        assert(full =~= seq![tr_my(fm, ft)].add(r.1));
        assert forall|i: int| 0 <= i < q.len() implies
            insn_m(#[trigger] full[i]) <= insn_m(q[i]) && itx_m(full[i]) == itx_m(q[i]) by {
            if i > 0 {
                assert(full[i] == r.1[i - 1]);
                assert(q[i] == df[i - 1]);
            }
        }
    }
}

// every op of a fitting queue fits the text before it
pub proof fn lemma_fitq_at(d: Seq<char>, q: Seq<int>, i: int)
    requires fitq(d, q), 0 <= i < q.len(),
    ensures fits(fold(d, q.subrange(0, i)), q[i]),
    decreases i,
{
    if i == 0 {
        assert(q.subrange(0, 0) =~= Seq::<int>::empty());
    } else {
        let df = q.drop_first();
        let d1 = ap(d, q[0]);
        lemma_fitq_at(d1, df, i - 1);
        let qi = q.subrange(0, i);
        assert(qi[0] == q[0]);
        assert(qi.drop_first() =~= df.subrange(0, i - 1));
        assert(df[i - 1] == q[i]);
    }
}

/// The theorem on op sequences. `o` is the agent's op, made against text `d`; `q` the daemon ops
/// applied since (each editor's edit, as the daemon applied it). `tt(o, q)` is what
/// `transform_through_operations` computes: `o` rebased over `q`, and `q` rebased over `o`.
pub proof fn theorem_keep(d: Seq<char>, o: int, q: Seq<int>)
    requires
        fitq(d, q), fits(d, o),
        insn_m(o) <= 1,
        forall|i: int| 0 <= i < q.len() ==> insn_m(#[trigger] q[i]) <= 1,
    ensures ({
        let r = tt(o, q);
        let daemon_text = fold(d, q);
        &&& fits(daemon_text, r.0)
        // (1) the daemon's text after the agent's edit is the same text as when the agent's edit
        //     comes first and the editor edits are rebased over it: neither order is lost
        &&& ap(daemon_text, r.0) == fold(ap(d, o), r.1)
        // (2) the agent's inserted text is in the daemon's text, as one run
        &&& has(ap(daemon_text, r.0), itx_m(o))
        // (3) no editor edit loses its inserted text to the agent's edit: with the agent's edit applied
        //     first, each rebased editor edit fits and leaves its inserted text as one run
        &&& forall|i: int| 0 <= i < q.len() ==> {
                let e = fold(ap(d, o), r.1.subrange(0, i));
                fits(e, #[trigger] r.1[i]) && has(ap(e, r.1[i]), itx_m(q[i]))
            }
    }),
{
    lemma_tt_fit(d, o, q);
    lemma_tt(d, o, q);
    lemma_tt_ins(o, q);
    let r = tt(o, q);
    axiom_out_has(fold(d, q), r.0);
    assert forall|i: int| 0 <= i < q.len() implies ({
        let e = fold(ap(d, o), r.1.subrange(0, i));
        fits(e, #[trigger] r.1[i]) && has(ap(e, r.1[i]), itx_m(q[i]))
    }) by {
        lemma_fitq_at(ap(d, o), r.1, i);
        axiom_out_has(fold(ap(d, o), r.1.subrange(0, i)), r.1[i]);
    }
}

// ---------------- the real daemon code ----------------
/// The real `OTServer::apply_editor_operation` (corr-checked copy in panic_wired.rs) on the agent's
/// edit. `s` is the server's state before; `rev` the revision the agent sent.
pub fn agent_edit_keeps_both(srv: &mut OTServer, red: RevisionedEditorTextDelta)
    -> (r: Result<(TextDelta, Vec<RevisionedEditorTextDelta>)>)
    requires
        wf2(old(srv)@), old(srv).editor_revision < usize::MAX,
        // the agent's edit has at most one inserted run, and so does each daemon edit not yet confirmed
        insn_m(ed_op(red.delta)) <= 1,
        forall|i: int| 0 <= i < old(srv)@.q.len() ==> insn_m(#[trigger] old(srv)@.q[i]) <= 1,
    ensures
        r is Ok ==> ({
            let s = old(srv)@;
            let k = (red.revision - confirmed(s)) as int;
            let d = fold(s.lc, s.q.subrange(0, k));          // the text the agent edited
            let q1 = s.q.subrange(k, s.q.len() as int);      // daemon edits it had not seen
            let o = ed_op(red.delta);
            let rr = tt(o, q1);
            &&& confirmed(s) <= red.revision <= s.dr
            // the daemon's text now
            &&& final(srv).current_content@ == ap(s.cur, rr.0)
            &&& final(srv).current_content@ == fold(ap(d, o), rr.1)
            &&& has(final(srv).current_content@, itx_m(o))
            &&& forall|i: int| 0 <= i < q1.len() ==> {
                    let e = fold(ap(d, o), rr.1.subrange(0, i));
                    fits(e, #[trigger] rr.1[i]) && has(ap(e, rr.1[i]), itx_m(q1[i]))
                }
        }),
{
    let ghost s = srv@;
    let ghost rev = red.revision;
    let ghost o = ed_op(red.delta);
    let r = srv.apply_editor_operation(red);
    proof {
        if r is Ok {
            let k = (rev - confirmed(s)) as int;
            let d = fold(s.lc, s.q.subrange(0, k));
            let q1 = s.q.subrange(k, s.q.len() as int);
            lemma_fold_split(s.lc, s.q, k);
            lemma_fitq_split(s.lc, s.q, k);
            assert forall|i: int| 0 <= i < q1.len() implies insn_m(#[trigger] q1[i]) <= 1 by {
                assert(q1[i] == s.q[i + k]);
            }
            theorem_keep(d, o, q1);
        }
    }
    r
}

} // verus!
fn main() {}
