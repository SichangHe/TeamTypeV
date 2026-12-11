// Several files share one pending-writes copy. Source modeled: daemon.rs `PendingWrites` (one
// `list` of records and one `unsaved` flag), `mark_pending` (`or_insert_with` for every path of a
// batch, one save if a record was added), `unmark_pending_many` (one save for a batch),
// `save_pending` (the whole list replaces the copy atomically, or the failure is remembered),
// `record_unrecorded` (the gate in `persist`), `write_files_batched`.
//
// The per-file model is ../../daemon_proof/pending_copy.rs (copied below unchanged, from
// `struct S` to `inv`). Here a step of one file's records rewrites the copy of every file, and a
// save of the document saves every file. Theorem: whenever the daemon dies, every file's restart
// merges from the right base (`restart_ok`). Negatives: `negative/multi_mark_overwrites.rs`
// (`insert` instead of `or_insert`: a record made before Git loses its base when the file changes
// again, and a kill before the save drops Git's change) and `negative/multi_copy_only_batch.rs`.
//
// The try_write_file retry: a failed write leaves the record and the file deferred (no step);
// `WriteFile` may happen any later time, also after Git (`Outside`) and further changes.
use vstd::prelude::*;
verus! {

pub struct S {
    pub d: nat,   // changes of the shared text: in the running document,
    pub sd: nat,  // in the saved document,
    pub fd: nat,  // in the file
    pub o: nat,   // changes other programs made to the file,
    pub m: nat,   // of which the running document has merged this many,
    pub sm: nat,  // and the saved document this many
    pub rec: Option<nat>,           // the record: `o` when the document last agreed with the file
    pub rec_disk: Option<nat>,      // its copy on disk
    pub unsaved: bool,              // writing the copy failed
    pub marker: Option<nat>,        // merge base kept in the document while a write is pending
    pub saved_marker: Option<nat>,  // as the saved document has it
    pub writing: bool,              // the file is replaced, the record not yet cleared
}

pub enum Step {
    Outside,
    Mark { ok: bool },
    Change,
    Merge,
    Save,
    WriteFile,
    Unmark { ok: bool },
    Retry { ok: bool },
}

// `save_pending`: the copy becomes the record, or the failure is remembered.
pub open spec fn copy(s: S, ok: bool) -> S {
    if ok { S { rec_disk: s.rec, unsaved: false, ..s } } else { S { unsaved: true, ..s } }
}

pub open spec fn enabled(s: S, st: Step) -> bool {
    match st {
        Step::Outside => true,
        Step::Mark { .. } => s.rec is None,
        // the document changes (a peer's or an editor's edit) only for a marked file
        Step::Change => s.rec is Some && !s.writing,
        Step::Merge => s.rec is Some && !s.writing && s.m < s.o,
        // `persist` saves nothing until the copy is written
        Step::Save => !s.unsaved,
        // the document is saved before the file is replaced
        Step::WriteFile => s.rec is Some && !s.writing && s.m == s.o && s.sd == s.d && s.sm == s.m,
        Step::Unmark { .. } => s.writing,
        Step::Retry { .. } => s.unsaved,
    }
}

pub open spec fn next(s: S, st: Step) -> S {
    match st {
        Step::Outside => S { o: s.o + 1, ..s },
        Step::Mark { ok } => copy(S { rec: Some(s.m), ..s }, ok),
        Step::Change => S { d: s.d + 1, ..s },
        Step::Merge => S { m: s.o, marker: Some(s.o), ..s },
        Step::Save => S { sd: s.d, sm: s.m, saved_marker: s.marker, ..s },
        Step::WriteFile => S { fd: s.d, writing: true, ..s },
        Step::Unmark { ok } => copy(S { rec: None, marker: None, writing: false, ..s }, ok),
        Step::Retry { ok } => copy(s, ok),
    }
}

// The base a restart merges the file from: the saved document's marker, else the copy's.
pub open spec fn restart_base(s: S, copied: nat) -> nat {
    match s.saved_marker { Some(x) => x, None => copied }
}

pub open spec fn restart_ok(s: S) -> bool {
    match s.rec_disk {
        Some(b) => restart_base(s, b) == s.sm,
        None => s.fd == s.sd,
    }
}

pub open spec fn inv(s: S) -> bool {
    &&& s.fd <= s.sd <= s.d
    &&& s.sm <= s.m <= s.o
    &&& (s.rec is None ==> s.d == s.fd && s.m == s.sm && s.marker is None && !s.writing)
    &&& (s.rec matches Some(r) ==> (match s.marker { Some(x) => x, None => r }) == s.m)
    &&& (s.rec matches Some(r) ==> s.saved_marker is None ==> r == s.sm)
    &&& (s.saved_marker matches Some(x) ==> x == s.sm)
    &&& (!s.unsaved ==> s.rec_disk == s.rec)
    &&& (s.rec_disk matches Some(b) ==> s.saved_marker is None ==> b == s.sm)
    &&& (s.rec_disk is None ==> s.fd == s.sd)
    &&& (s.writing ==> s.fd == s.d && s.sm == s.m)
}

pub open spec fn init() -> S {
    S {
        d: 0, sd: 0, fd: 0, o: 0, m: 0, sm: 0,
        rec: None, rec_disk: None, unsaved: false,
        marker: None, saved_marker: None, writing: false,
    }
}

// ---------------- Several files ----------------

// Files are naturals; `unsaved` is the one flag of `PendingWrites` (the files' own copies of it
// are ignored: `at` puts the shared one in).
pub struct M {
    pub f: spec_fn(nat) -> S,
    pub unsaved: bool,
}

pub open spec fn at(g: M, p: nat) -> S { S { unsaved: g.unsaved, ..(g.f)(p) } }

pub enum MStep {
    // a step of one file that leaves the copy alone
    Local { p: nat, st: Step },
    // `mark_pending(ps)`: every path of the batch without a record gets one (`or_insert_with`);
    // the copy is saved once if one was added
    Mark { ps: Set<nat>, ok: bool },
    // `unmark_pending_many(ps)` after `write_files_batched` wrote them
    Unmark { ps: Set<nat>, ok: bool },
    // `persist`: the whole document is saved (gated by `record_unrecorded`)
    Save,
    // `record_unrecorded` retrying the copy
    Retry { ok: bool },
}

pub open spec fn local(st: Step) -> bool {
    st is Outside || st is Change || st is Merge || st is WriteFile
}

pub open spec fn mark_adds(g: M, ps: Set<nat>) -> bool { exists|p: nat| ps.contains(p) && (g.f)(p).rec is None }

pub open spec fn marked(s: S, inbatch: bool) -> S {
    if inbatch { S { rec: Some(s.m), ..s } } else { s }  // NEGATIVE: insert, not or_insert
}

pub open spec fn unmarked(s: S, inbatch: bool) -> S {
    if inbatch { S { rec: None, marker: None, writing: false, ..s } } else { s }
}

// the copy of every file after `save_pending`
pub open spec fn copied(f: spec_fn(nat) -> S, ok: bool) -> M {
    M { f: |q: nat| if ok { S { rec_disk: f(q).rec, ..f(q) } } else { f(q) }, unsaved: !ok }
}

pub open spec fn menabled(g: M, st: MStep) -> bool {
    match st {
        MStep::Local { p, st } => local(st) && enabled(at(g, p), st),
        MStep::Mark { ps, ok } => true,
        MStep::Unmark { ps, ok } => forall|p: nat| ps.contains(p) ==> (g.f)(p).writing,
        MStep::Save => !g.unsaved,
        MStep::Retry { ok } => g.unsaved,
    }
}

pub open spec fn mnext(g: M, st: MStep) -> M {
    match st {
        MStep::Local { p, st } => M { f: |q: nat| if q == p { next((g.f)(q), st) } else { (g.f)(q) }, ..g },
        MStep::Mark { ps, ok } =>
            if mark_adds(g, ps) { copied(|q: nat| marked((g.f)(q), ps.contains(q)), ok) } else { g },
        MStep::Unmark { ps, ok } => copied(|q: nat| unmarked((g.f)(q), ps.contains(q)), ok),
        MStep::Save => M { f: |q: nat| S { sd: (g.f)(q).d, sm: (g.f)(q).m, saved_marker: (g.f)(q).marker, ..(g.f)(q) }, ..g },
        MStep::Retry { ok } => copied(g.f, ok),
    }
}

pub open spec fn minv(g: M) -> bool { forall|p: nat| #[trigger] inv(at(g, p)) }

pub open spec fn minit() -> M { M { f: |q: nat| init(), unsaved: false } }

// A rewrite of the copy caused by another file keeps a file's invariant.
proof fn lemma_copy(s: S, ok: bool) requires inv(s) ensures inv(copy(s, ok)) {}

proof fn lemma_minit() ensures minv(minit()) {
    assert forall|p: nat| #[trigger] inv(at(minit(), p)) by {}
}

proof fn lemma_mstep(g: M, st: MStep) requires minv(g), menabled(g, st) ensures minv(mnext(g, st)) {
    let h = mnext(g, st);
    assert forall|p: nat| #[trigger] inv(at(h, p)) by {
        let s = at(g, p);
        assert(inv(s));
        match st {
            MStep::Local { p: q, st: l } => {
                if q == p {
                    lemma_step(s, l);
                    assert(at(h, p) == next(s, l));
                } else {
                    assert(at(h, p) == s);
                }
            }
            MStep::Mark { ps, ok } => {
                if mark_adds(g, ps) {
                    if ps.contains(p) && s.rec is None {
                        assert(enabled(s, Step::Mark { ok }));
                        lemma_step(s, Step::Mark { ok });
                        assert(at(h, p) == next(s, Step::Mark { ok }));
                    } else {
                        lemma_copy(s, ok);
                        assert(at(h, p) == copy(s, ok));
                    }
                }
            }
            MStep::Unmark { ps, ok } => {
                if ps.contains(p) {
                    assert(enabled(s, Step::Unmark { ok }));
                    lemma_step(s, Step::Unmark { ok });
                    assert(at(h, p) == next(s, Step::Unmark { ok }));
                } else {
                    lemma_copy(s, ok);
                    assert(at(h, p) == copy(s, ok));
                }
            }
            MStep::Save => {
                lemma_step(s, Step::Save);
                assert(at(h, p) == next(s, Step::Save));
            }
            MStep::Retry { ok } => {
                lemma_step(s, Step::Retry { ok });
                assert(at(h, p) == next(s, Step::Retry { ok }));
            }
        }
    }
}

// Whenever the daemon dies, every file's restart merges from the right base.
proof fn theorem_every_file_restarts_right(g: M, p: nat) requires minv(g) ensures restart_ok(at(g, p)) {
    assert(inv(at(g, p)));
    theorem_restart_merges_from_the_right_base(at(g, p));
}

proof fn lemma_init() ensures inv(init()) {}

proof fn lemma_step(s: S, st: Step) requires inv(s), enabled(s, st) ensures inv(next(s, st)) {}

proof fn theorem_restart_merges_from_the_right_base(s: S) requires inv(s) ensures restart_ok(s) {}

// Non-vacuity, two files. File 0 is marked, Git changes it (`Outside`), `finish_git`'s rescan
// merges Git's change; a peer changes file 0 again (marked again: the record keeps base 0) and
// file 1 (marked: the copy is rewritten). Clearing file 1's record after its write fails; file 0's
// later write is retried after a save. A kill at each point restarts right.
proof fn witness() {
    let g0 = minit();
    assert(set![0nat].contains(0nat) && (g0.f)(0nat).rec is None);
    assert(mark_adds(g0, set![0nat]));
    let g1 = mnext(g0, MStep::Mark { ps: set![0nat], ok: true });
    assert(at(g1, 0).rec == Some(0nat) && at(g1, 0).rec_disk == Some(0nat));
    let g2 = mnext(g1, MStep::Local { p: 0, st: Step::Outside });
    assert(menabled(g1, MStep::Local { p: 0, st: Step::Outside }));
    assert(menabled(g2, MStep::Local { p: 0, st: Step::Merge }));
    let g3 = mnext(g2, MStep::Local { p: 0, st: Step::Merge });
    assert(at(g3, 0).m == 1 && at(g3, 0).marker == Some(1nat));
    let g4 = mnext(g3, MStep::Local { p: 0, st: Step::Change });
    let ps = set![0nat, 1nat];
    assert(ps.contains(1nat) && (g4.f)(1nat).rec is None);
    assert(mark_adds(g4, ps));
    let g5 = mnext(g4, MStep::Mark { ps, ok: true });
    // or_insert: file 0 keeps the base it had before Git
    assert(at(g5, 0).rec == Some(0nat) && at(g5, 0).rec_disk == Some(0nat));
    assert(at(g5, 1).rec == Some(0nat));
    // killed here: file 0 restarts from base 0, which is what the saved document merged (nothing)
    assert(restart_ok(at(g5, 0)) && at(g5, 0).sm == 0);
    let g6 = mnext(g5, MStep::Save);
    assert(at(g6, 0).saved_marker == Some(1nat) && restart_ok(at(g6, 0)));
    assert(menabled(g6, MStep::Local { p: 1, st: Step::WriteFile }));
    let g7 = mnext(g6, MStep::Local { p: 1, st: Step::WriteFile });
    assert(menabled(g7, MStep::Unmark { ps: set![1nat], ok: false }));
    let g8 = mnext(g7, MStep::Unmark { ps: set![1nat], ok: false });
    assert(g8.unsaved && !menabled(g8, MStep::Save));
    assert(at(g8, 1).rec_disk == Some(0nat) && at(g8, 1).rec is None);
    let g9 = mnext(g8, MStep::Retry { ok: true });
    assert(at(g9, 1).rec_disk is None && at(g9, 0).rec_disk == Some(0nat) && menabled(g9, MStep::Save));
    assert(menabled(g9, MStep::Local { p: 0, st: Step::WriteFile }));
    let g10 = mnext(g9, MStep::Local { p: 0, st: Step::WriteFile });
    assert(restart_ok(at(g10, 0)) && restart_ok(at(g10, 1)));
}

// A reachable state that breaks the theorem: Git's change merged, the file marked again, killed
// before the save: the copy says base 1, the saved document has merged nothing (Git's change lost).
proof fn counterexample() {
    let g0 = minit();
    assert(set![0nat].contains(0nat) && (g0.f)(0nat).rec is None);
    let g1 = mnext(g0, MStep::Mark { ps: set![0nat], ok: true });
    let g3 = mnext(mnext(g1, MStep::Local { p: 0, st: Step::Outside }), MStep::Local { p: 0, st: Step::Merge });
    assert(set![0nat, 1nat].contains(1nat) && (g3.f)(1nat).rec is None);
    let g4 = mnext(g3, MStep::Mark { ps: set![0nat, 1nat], ok: true });
    assert(at(g4, 0).rec_disk == Some(1nat) && at(g4, 0).saved_marker is None && at(g4, 0).sm == 0);
    assert(!restart_ok(at(g4, 0)));
}
} // verus!
fn main() {}
