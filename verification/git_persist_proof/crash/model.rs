// Crash-consistency model of one shared file: persisted document, disk file, pending record, and
// the displaced file kept by a swap that found an outside write.
// Source modeled: daemon.rs persist (cleanup of displaced_unsaved after a successful save),
// mark_pending, unmark_pending, rebase_pending, try_write_file, ensure_file_has_bytes,
// apply_pending_writes, recover_displaced (merged_marker, stored `.base`), git deferral
// (git_running), save_and_hand_over; sandbox.rs replace_file_keeping.
// Outside writes may happen at any point, including between the daemon's scan and its swap.
// Every change to the document, a peer's or an editor's, is followed by `Mark` before any write is
// attempted or deferred (`write_file_now`, `write_file` and `try_write_file` call `mark_pending`);
// negative/mark_never_records.rs shows what the invariant says if one does not.
// This opaque-merge model cannot tell `insert` from `or_insert`;
// ../pending/negative/multi_mark_overwrites.rs shows `or_insert` is needed across Git.
use vstd::prelude::*;
verus! {

type V = Option<nat>; // file content; None = file missing

#[derive(PartialEq, Eq)]
pub enum Pc { Idle, Recvd, Marked, Scanned, Saved, Persisted, Written, Skipped, Rebased, MSaved }

pub struct S {
    pub d: V,                // in-memory document value (volatile)
    pub pd: V,               // persisted document (.teamtypev/doc)
    pub disk: V,             // the shared file on disk
    pub pend: Option<V>,     // pending-writes record: Some(base)
    pub agreed: V,           // disk_content (volatile)
    pub ahead: bool,         // vestigial ghost (always false)
    pub fo: bool,            // ghost: disk was last written by an outside actor (or Git)
    pub git: bool,           // git_running (volatile)
    pub pc: Pc,              // position inside the single actor handler (volatile)
    pub kept: Option<(V, V)>,// displaced file on disk: (stored base `.base`, displaced bytes)
    pub m: bool,             // merged marker in the in-memory document
    pub pm: bool,            // merged marker in the saved document
    pub n: nat,              // ghost: applications of the kept file's edit in the in-memory document
    pub pn: nat,             // ghost: the same in the saved document
    pub lost: bool,          // ghost: a displaced file was removed before a save held its edit
}

pub uninterp spec fn merge(base: V, shared: V, outside: V) -> V; // OT three-way merge: trusted, opaque

pub enum Step { Recv(V), Mark, Rebase, MergeSave(V), CleanupM, NoWrite, UnmarkS, Defer, ScanW(V), PersistW,
    CleanupW, WriteW, UnmarkW, Persister, CleanupI, Outside(V), ScanI(V), Retry, GitStart, GitFinish }

// persist(): the document and its marker are saved together (one atomic file replace)
pub open spec fn saved(s: S) -> S { S { pd: s.d, pm: s.m, pn: s.n, ..s } }

// persist() after a successful save: removes the merged displaced file, then drops its marker
pub open spec fn cleaned(s: S) -> S {
    if s.kept is Some && s.m && s.pm { S { kept: None, m: false, pm: false, n: 0, pn: 0, lost: s.lost || s.pn != 1, ..s } } else { s }
}

pub open spec fn next(s: S, st: Step, t: S) -> bool {
    match st {
        Step::Recv(v) => s.pc == Pc::Idle && t == S { d: v, pc: Pc::Recvd, ..s },
        // mark_pending: record the base unless a record exists (`or_insert`)
        Step::Mark => s.pc == Pc::Recvd && t == S {
            pend: if s.pend is Some { s.pend } else { Some(s.agreed) }, pc: Pc::Marked, ..s },
        // write_file while Git runs: deferred
        Step::Defer => s.pc == Pc::Marked && s.git && t == S { pc: Pc::Idle, ..s },
        // try_write_file starts with file_created_or_changed (reads disk, merges); w = merge result
        Step::ScanW(w) => s.pc == Pc::Marked && !s.git
            && t == S { agreed: s.disk, d: if s.disk == s.agreed { s.d } else { w }, pc: Pc::Scanned, ..s },
        // ensure_file_has_bytes: persist() before replace_file ...
        Step::PersistW => s.pc == Pc::Scanned && t == S { pc: Pc::Saved, ..saved(s) },
        // ... whose cleanup step may be separated from the save by a kill
        Step::CleanupW => s.pc == Pc::Saved && t == S { pc: Pc::Persisted, ..cleaned(s) },
        // replace_file_keeping (atomic exchange). No assumption about the disk: if it differs from
        // what the scan read, the displaced bytes stay in a file, with the base read by the scan.
        Step::WriteW => s.pc == Pc::Persisted && t == S {
            disk: s.d, agreed: s.d, fo: false, ahead: false, pc: Pc::Written,
            kept: if s.disk != s.agreed { Some((s.agreed, s.disk)) } else { s.kept }, ..s },
        // ensure_file_has_bytes returns early when the disk already has the bytes: persists, no write
        Step::NoWrite => s.pc == Pc::Scanned && s.disk == s.d && t == S { agreed: s.disk, pc: Pc::Skipped, ..cleaned(saved(s)) },
        Step::UnmarkS => s.pc == Pc::Skipped && t == S { pend: None, pc: Pc::Idle, ..s },
        // displaced bytes found: the record's base becomes the bytes just written (`rebase_pending`),
        Step::Rebase => s.pc == Pc::Written && s.kept is Some && !s.m
            && t == S { pend: Some(s.d), pc: Pc::Rebased, ..s },
        // then the merge (w) is applied with its marker and saved (`persist`),
        Step::MergeSave(w) => s.pc == Pc::Rebased
            && t == S { d: w, m: true, n: s.n + 1, pc: Pc::MSaved, ..saved(S { d: w, m: true, n: s.n + 1, ..s }) },
        // then the displaced file is removed and the write is retried
        Step::CleanupM => s.pc == Pc::MSaved && t == S { pc: Pc::Scanned, ..cleaned(s) },
        Step::UnmarkW => s.pc == Pc::Written && s.kept is None && t == S { pend: None, pc: Pc::Idle, ..s },
        // the save that ends each message (the actor handles messages one at a time)
        Step::Persister => s.pc == Pc::Idle && t == S { ahead: false, ..saved(s) },
        Step::CleanupI => s.pc == Pc::Idle && t == cleaned(s),
        // outside program or Git: at any time
        Step::Outside(w) => t == S { disk: w, fo: true, ..s },
        // watcher/rescan/finish_git: file_created_or_changed
        Step::ScanI(w) => s.pc == Pc::Idle && !s.git && t == S {
            agreed: s.disk,
            d: if s.disk == s.agreed { s.d } else if s.pend is None { s.disk } else { w },
            ..s },
        // finish_git re-runs deferred writes
        Step::Retry => s.pc == Pc::Idle && !s.git && s.pend is Some && t == S { pc: Pc::Marked, ..s },
        Step::GitStart => s.pc == Pc::Idle && !s.git && t == S { git: true, ..s },
        Step::GitFinish => s.pc == Pc::Idle && s.git && t == S { git: false, ..s },
    }
}

pub open spec fn inv(s: S) -> bool {
    // A: the daemon's belief about the disk is right unless an outside actor wrote it
    &&& (s.agreed == s.disk || s.fo)
    // B: with no record and no displaced file, between handlers the document equals the belief
    &&& (s.pc == Pc::Idle && s.pend is None && s.kept is None ==> s.d == s.agreed)
    // C: without outside writes the disk is never unrelated to the persisted document,
    //    except that a record holds exactly the disk's content
    &&& (!s.fo && s.pend is Some ==> (s.disk == s.pd || s.pend->Some_0 == s.disk))
    &&& (!s.fo && s.pend is None ==> s.disk == s.pd)
    &&& (s.pc == Pc::Skipped ==> s.pd == s.d && s.agreed == s.d && (s.disk == s.d || s.fo) && s.kept is None)
    // D: inside a write the record exists and (without outside writes) holds the disk's content
    &&& ((s.pc == Pc::Marked || s.pc == Pc::Scanned || s.pc == Pc::Saved || s.pc == Pc::Persisted || s.pc == Pc::Skipped) ==>
            (s.pend is Some && (!s.fo ==> s.pend->Some_0 == s.disk)))
    // E: between handlers a record is exact unless an outside actor wrote the disk
    &&& (s.pc == Pc::Idle && s.pend is Some ==> (s.pend->Some_0 == s.disk || s.fo))
    &&& (s.pc == Pc::Recvd && s.pend is Some ==> (s.pend->Some_0 == s.disk || s.fo))
    // I: Git cannot start inside a handler
    &&& ((s.pc == Pc::Scanned || s.pc == Pc::Saved || s.pc == Pc::Persisted || s.pc == Pc::Written
          || s.pc == Pc::Skipped || s.pc == Pc::Rebased || s.pc == Pc::MSaved) ==> !s.git)
    // R: after the displaced bytes were found, the record holds the bytes the daemon wrote
    &&& (s.pc == Pc::Rebased ==> s.pend is Some && s.pend->Some_0 == s.d && s.pd == s.d && s.agreed == s.d
          && (s.disk == s.d || s.fo) && s.kept is Some && !s.m)
    &&& (s.pc == Pc::MSaved ==> s.pend is Some && s.kept is Some && s.m && s.pm && s.pd == s.d
          && (!s.fo ==> s.pend->Some_0 == s.disk) && (s.agreed == s.disk || s.fo))
    // F: persisted before written
    &&& ((s.pc == Pc::Saved || s.pc == Pc::Persisted) ==> s.pd == s.d)
    &&& (s.pc == Pc::Written ==> s.pd == s.d && (s.disk == s.d || s.fo) && s.agreed == s.d && s.pend is Some
          && (s.kept is Some ==> !s.m))
    // X: exactly-once bookkeeping for the displaced file
    &&& s.n <= 1 && s.pn <= s.n
    &&& (s.kept is None ==> s.n == 0 && s.pn == 0 && !s.m && !s.pm)
    &&& (s.kept is Some ==> ((s.m <==> s.n == 1) && (s.pm <==> s.pn == 1)))
    &&& (s.kept is Some ==> s.pend is Some)
    // an unmerged displaced file exists only inside the handler that made it
    &&& (s.kept is Some && !s.m ==> (s.pc == Pc::Written || s.pc == Pc::Rebased))
    // the swap never runs while a displaced file is kept (persist cleaned it)
    &&& (s.pc == Pc::Persisted ==> s.kept is None)
    &&& (s.pc == Pc::Saved && s.kept is Some ==> s.m && s.pm)
    &&& ((s.pc == Pc::Scanned || s.pc == Pc::Marked || s.pc == Pc::Recvd) && s.kept is Some ==> s.m)
    &&& !s.ahead && !s.lost
}

pub open spec fn init(s: S) -> bool {
    s.pd == s.disk && s.d == s.disk && s.agreed == s.disk && s.pend is None && !s.ahead && !s.fo && !s.git
        && s.pc == Pc::Idle && s.kept is None && !s.m && !s.pm && s.n == 0 && s.pn == 0 && !s.lost
}

// Restart part 1 (apply_pending_writes + the scan): volatile state is reloaded from the saved document.
pub open spec fn restart0(s: S) -> S {
    let r = S { m: s.pm, n: s.pn, git: false, ahead: false, pc: Pc::Idle, ..s };
    match s.pend {
        None => S { d: s.disk, agreed: s.disk, ..r },
        Some(b) =>
            if s.disk == s.pd { S { d: s.pd, pend: None, agreed: s.disk, ..r } }
            else if s.disk == b { S { d: s.pd, agreed: s.disk, ..r } }
            else { S { d: merge(b, s.pd, s.disk), agreed: s.disk, ..r } },
    }
}

// Restart part 2 (recover_displaced): a file whose marker is saved is only removed; otherwise it
// is merged against its stored base and marked (removed after the next save); the pending record's
// base becomes the disk (`rebase_pending`), so a kill after that save and before the write keeps the merge.
pub open spec fn restart(s: S) -> S {
    let r = restart0(s);
    match s.kept {
        None => r,
        Some((b, x)) =>
            if s.pm { S { kept: None, m: false, pm: false, n: 0, pn: 0, lost: r.lost || s.pn != 1, ..r } }
            else { S { d: merge(b, r.d, x), m: true, n: r.n + 1, pend: Some(r.disk), ..r } },
    }
}

proof fn theorem_git_isolation(s: S, st: Step, t: S)
    requires inv(s), s.git, next(s, st, t),
    ensures t.disk != s.disk ==> st is Outside, t.pd != s.pd ==> st is Persister,
        st is WriteW ==> false,
{}

proof fn lemma_init(s: S) requires init(s) ensures inv(s) {}

proof fn lemma_step(s: S, st: Step, t: S) requires inv(s), next(s, st, t) ensures inv(t) {
    match st {
        Step::NoWrite => {}
        Step::UnmarkS => {}
        Step::Recv(v) => {}
        Step::Mark => {}
        Step::Defer => {}
        Step::ScanW(w) => {}
        Step::PersistW => {}
        Step::CleanupW => {}
        Step::WriteW => {}
        Step::Rebase => {}
        Step::MergeSave(w) => {}
        Step::CleanupM => {}
        Step::UnmarkW => {}
        Step::Persister => {}
        Step::CleanupI => {}
        Step::Outside(w) => {}
        Step::ScanI(w) => {}
        Step::Retry => {}
        Step::GitStart => {}
        Step::GitFinish => {}
    }
}

// Killed at any reachable point, then restarted:
// - the restarted state is invariant again (a kill during recovery is covered);
// - exactly once: a kept displaced edit is in the recovered document exactly once (n == 1),
//   never merged a second time when its merge was already saved, and never lost;
// - with no outside write and no unmerged displaced file, the document is exactly the persisted one.
proof fn theorem_restart(s: S)
    requires inv(s),
    ensures
        inv(restart(s)),
        restart(s).n <= 1,
        s.kept is Some && s.pn == 1 ==> restart(s).d == restart0(s).d,
        s.kept is Some && !s.pm ==> restart(s).kept is Some && restart(s).n == 1 && restart(s).m,
        s.kept is Some && s.pm ==> restart(s).kept is None && s.pn == 1,
        !s.fo && (s.kept is None || s.pm) ==> restart(s).d == s.pd,
        (s.fo && s.pend is None && s.kept is None) ==> restart(s).d == s.disk,
{}

// Non-vacuity: (1) killed after the write, before clearing the record; (2) an outside write between
// the scan and the swap is displaced, merged and saved, and a kill before the cleanup does not merge
// it again.
proof fn witness_trace() {
    let s0 = S { d: Some(1nat), pd: Some(1nat), disk: Some(1nat), pend: None, agreed: Some(1nat), fo: false,
        ahead: false, git: false, pc: Pc::Idle, kept: None, m: false, pm: false, n: 0, pn: 0, lost: false };
    let s1 = S { d: Some(2nat), pc: Pc::Recvd, ..s0 };
    let s2 = S { pend: Some(Some(1nat)), pc: Pc::Marked, ..s1 };
    let s3 = S { pc: Pc::Scanned, ..s2 };
    let s4 = S { pd: Some(2nat), pc: Pc::Saved, ..s3 };
    let s4b = S { pc: Pc::Persisted, ..s4 };
    let s5 = S { disk: Some(2nat), agreed: Some(2nat), pc: Pc::Written, ..s4b };
    assert(init(s0));
    assert(next(s0, Step::Recv(Some(2nat)), s1));
    assert(next(s1, Step::Mark, s2));
    assert(next(s2, Step::ScanW(None), s3));
    assert(next(s3, Step::PersistW, s4));
    assert(next(s4, Step::CleanupW, s4b));
    assert(next(s4b, Step::WriteW, s5));
    assert(inv(s5));
    assert(s5.pend == Some(Some(1nat)) && s5.disk == s5.pd && s5.pend->Some_0 != s5.disk);
    assert(restart(s5).d == Some(2nat) && restart(s5).pend is None);

    // (2) outside write 7 lands between the scan and the swap
    let o = S { disk: Some(7nat), fo: true, ..s4b };
    assert(next(s4b, Step::Outside(Some(7nat)), o));
    let w = S { disk: Some(2nat), agreed: Some(2nat), fo: false, pc: Pc::Written,
        kept: Some((Some(1nat), Some(7nat))), ..o };
    assert(next(o, Step::WriteW, w));
    let r = S { pend: Some(Some(2nat)), pc: Pc::Rebased, ..w };
    assert(next(w, Step::Rebase, r));
    let ms = S { d: Some(9nat), pd: Some(9nat), m: true, pm: true, n: 1, pn: 1, pc: Pc::MSaved, ..r };
    assert(next(r, Step::MergeSave(Some(9nat)), ms));
    assert(inv(ms));
    // killed before the displaced file is removed: no second merge, file removed
    assert(restart(ms).kept is None && restart(ms).d == restart0(ms).d);
    // killed before the merge was saved: merged exactly once
    assert(inv(w) && restart(w).n == 1 && restart(w).kept is Some);
}

// ---- Restart recovery decision: the real code's pure core, checked against `restart`. ----
// formerly corr (bool model of the decider; the real decider is now verified in place in disk_core.rs): crates/teamtype/src/daemon.rs :: enum PendingRecovery
/// What restart recovery does with one pending-write record (`apply_pending_writes`).
#[derive(Debug, PartialEq, Eq)]
enum PendingRecovery {
    /// The disk already holds the document's bytes: only clear the record.
    Finished,
    /// Merge the disk's bytes against the record's base, then write the result.
    MergeThenWrite,
    /// Peers deleted the file but it changed on disk: drop the record, the rescan shares the edit.
    KeepOutsideEdit,
    /// Write the document's file, or remove the disk file if the document has none.
    Write,
}
// formerly corr-end

// formerly corr (bool model of the decider; the real decider is now verified in place in disk_core.rs): crates/teamtype/src/daemon.rs :: pending_recovery
/// Pure decision of `apply_pending_writes`, mirrored by `restart` in the crash-consistency proof.
#[expect(clippy::fn_params_excessive_bools)]
fn pending_recovery(
    on_disk: bool,
    in_document: bool,
    disk_matches_document: bool,
    disk_matches_base: bool,
) -> (r: PendingRecovery)
    ensures
        (r == PendingRecovery::Finished) == (on_disk && in_document && disk_matches_document),
        (r == PendingRecovery::MergeThenWrite) == (on_disk && in_document && !disk_matches_document),
        (r == PendingRecovery::KeepOutsideEdit) == (on_disk && !in_document && !disk_matches_base),
        (r == PendingRecovery::Write) == (!on_disk || (!in_document && disk_matches_base)),
{
    if on_disk && in_document && disk_matches_document {
        PendingRecovery::Finished
    } else if on_disk && in_document {
        PendingRecovery::MergeThenWrite
    } else if on_disk && !disk_matches_base {
        PendingRecovery::KeepOutsideEdit
    } else {
        PendingRecovery::Write
    }
}
// formerly corr-end

/// The real decision on a model state after a kill: the document is the persisted one (`pd`),
/// `None` means missing. Result of `pending_recovery` with these flags.
spec fn recovery_flags_hold(s: S, r: PendingRecovery) -> bool {
    let on_disk = s.disk is Some;
    let in_document = s.pd is Some;
    let mdoc = on_disk && in_document && s.disk == s.pd;
    let mbase = on_disk && s.pend->Some_0 == s.disk;
    &&& (r == PendingRecovery::Finished) == (on_disk && in_document && mdoc)
    &&& (r == PendingRecovery::MergeThenWrite) == (on_disk && in_document && !mdoc)
    &&& (r == PendingRecovery::KeepOutsideEdit) == (on_disk && !in_document && !mbase)
    &&& (r == PendingRecovery::Write) == (!on_disk || (!in_document && mbase))
}

/// The real decision agrees with `restart` on every pending record: it clears the record exactly
/// where `restart` does (or removes an already-missing file), keeps the persisted document unless
/// the disk diverged from the record's base, and only merges where `restart` merges or the merge
/// is with base == disk (identity in the real OT merge; trusted, `merge` is opaque here). Stated for
/// `restart0` (the pending records); `recover_displaced` runs after it (`restart`).
proof fn lemma_recovery_matches_restart(s: S, r: PendingRecovery)
    requires s.pend is Some, recovery_flags_hold(s, r),
    ensures
        r == PendingRecovery::Finished ==> restart0(s).pend is None && restart0(s).d == s.pd,
        restart0(s).pend is None ==> r == PendingRecovery::Finished
            || (r == PendingRecovery::Write && s.disk is None && s.pd is None),
        r == PendingRecovery::MergeThenWrite ==> s.disk != s.pd
            && (restart0(s).d == s.pd || restart0(s).d == merge(s.pend->Some_0, s.pd, s.disk)),
        r == PendingRecovery::MergeThenWrite && s.disk == s.pend->Some_0 ==> restart0(s).d == s.pd,
        // Write with the file missing on disk: `restart` merges the deletion (`merge(b, pd, None)`);
        // the real code defers that to the scan at the start of `try_write_file` (not modeled here).
        r == PendingRecovery::Write ==> restart0(s).d == s.pd || s.disk is None,
        r == PendingRecovery::KeepOutsideEdit ==> s.pd is None && s.disk is Some
            && restart0(s).d == merge(s.pend->Some_0, s.pd, s.disk),
{}

/// Non-vacuity: every outcome of the decision is reachable from some model state.
proof fn witness_recovery() {
    let base = S { d: None, pd: Some(1), disk: Some(1), pend: Some(Some(0)), agreed: None,
        ahead: false, fo: false, git: false, pc: Pc::Idle, kept: None, m: false, pm: false,
        n: 0, pn: 0, lost: false };
    assert(recovery_flags_hold(base, PendingRecovery::Finished));
    let m = S { disk: Some(2), ..base };
    assert(recovery_flags_hold(m, PendingRecovery::MergeThenWrite));
    let k = S { pd: None, disk: Some(2), ..base };
    assert(recovery_flags_hold(k, PendingRecovery::KeepOutsideEdit));
    let w = S { disk: None, ..base };
    assert(recovery_flags_hold(w, PendingRecovery::Write));
}

} // verus!

fn main() {}
