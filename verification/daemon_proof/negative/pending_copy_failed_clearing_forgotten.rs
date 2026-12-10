// The pending-write record of one file and its copy on disk. Source modeled: daemon.rs
// `PendingWrites`, `mark_pending`, `unmark_pending_many`, `save_pending`, `record_unrecorded`
// (the gate in `persist`), `record_merged_base` (the merge base kept in the document) and what
// `apply_pending_writes` does with the copy after a restart.
//
// The daemon decides from the record in memory; `.teamtypev/pending-writes` is its copy, and a
// write of the copy can fail. Theorem: whenever the daemon dies, the restart merges the file
// correctly: with a copy of the record, the base it merges from is exactly what the saved
// document has merged of the other programs' changes (older: a change is merged twice; newer: a
// change is lost); without one, the saved document has no change that the file lacks (the
// restart takes the file's text as the newer one).
//
// Simplifications: one file; the file is replaced only when the daemon has merged every change
// of other programs (the real exchange returns what it displaced, and the daemon merges that).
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
        // NEGATIVE: a failed clearing of the record is forgotten (the copy keeps the record)
        Step::Unmark { ok } => {
            let cleared = S { rec: None, marker: None, writing: false, ..s };
            if ok { copy(cleared, true) } else { cleared }
        }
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

proof fn lemma_init() ensures inv(init()) {}

proof fn lemma_step(s: S, st: Step) requires inv(s), enabled(s, st) ensures inv(next(s, st)) {}

// Whenever the daemon dies, the restart merges the file correctly.
proof fn theorem_restart_merges_from_the_right_base(s: S) requires inv(s) ensures restart_ok(s) {}

// Non-vacuity: a peer's change is written while another program's change is merged, clearing
// the record fails, and the document changes again. The copy still names the old base, and
// nothing is saved until the copy is rewritten: a crash here loads a document that agrees with it.
proof fn witness() {
    let s1 = next(init(), Step::Mark { ok: true });
    let s2 = next(next(s1, Step::Change), Step::Outside);
    let s3 = next(next(s2, Step::Merge), Step::Save);
    let s4 = next(next(s3, Step::WriteFile), Step::Unmark { ok: false });
    assert(s4.rec is None && s4.rec_disk == Some(0nat) && s4.unsaved && s4.sm == 1);
    assert(enabled(s3, Step::WriteFile) && enabled(s4, Step::Mark { ok: false }));
    let s5 = next(next(s4, Step::Mark { ok: false }), Step::Change);
    assert(!enabled(s5, Step::Save));
    assert(restart_base(s5, 0) == 1 && restart_ok(s5));
    let s6 = next(s5, Step::Retry { ok: true });
    assert(s6.rec_disk == Some(1nat) && enabled(s6, Step::Save));
    assert(restart_ok(next(s6, Step::Save)));
}

// The mutant reaches a state where a restart merges from the wrong base: the copy keeps the
// base of a finished write, and a later save drops the marker that corrected it.
proof fn counterexample() {
    let s1 = next(init(), Step::Mark { ok: true });
    let s2 = next(next(s1, Step::Change), Step::Outside);
    let s3 = next(next(s2, Step::Merge), Step::Save);
    let s4 = next(next(s3, Step::WriteFile), Step::Unmark { ok: false });
    assert(enabled(s3, Step::WriteFile) && enabled(s4, Step::Save));
    assert(!restart_ok(next(s4, Step::Save)));
}

} // verus!
fn main() {}
