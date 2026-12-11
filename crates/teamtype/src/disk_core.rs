// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Pure core of the per-file decisions between the disk, the daemon's record of the disk
//! (`disk_content`) and the shared document, over the bytes themselves.
//!
//! Written in the Verus subset: this very file compiles with plain `cargo` (the `verus!` macro
//! erases the specs) and is verified by `verus`; see `verification/inplace/README.md`.
//! Each decision takes the bytes (`None`: no file, no record, or no shared text) and returns the
//! action and the record the daemon keeps afterwards. The safety properties proved:
//! - no outside edit is silently lost: bytes the daemon did not write (they differ from the
//!   record) are never dropped or overwritten unless they are already in the shared document
//! - the record tracks the disk: a merge is skipped exactly when the record equals the disk, and
//!   a removal stands exactly when the removed bytes are the record (or there is none)
//!
//! The glue in `daemon.rs` reads the disk and the document, says which bytes are UTF-8, and
//! performs the action (the merge itself, the writes, the removals).
// Verus takes neither closures in `map_or` nor `is_empty` on slices here.
#![expect(clippy::len_zero, clippy::option_if_let_else)]
use vstd::prelude::*;

verus! {

/// Bytes as a value: `None` is no file (or no record, no shared text).
pub open spec fn v(o: Option<&[u8]>) -> Option<Seq<u8>> {
    match o {
        Some(x) => Some(x@),
        None => None,
    }
}

/// `a == b` on bytes.
pub fn same(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// `a == b` on optional bytes.
pub fn same_opt(a: Option<&[u8]>, b: Option<&[u8]>) -> (r: bool)
    ensures
        r == (v(a) == v(b)),
{
    match (a, b) {
        (Some(x), Some(y)) => same(x, y),
        (None, None) => true,
        _ => false,
    }
}

/// What restart recovery does with one pending-write record (`apply_pending_writes`).
#[derive(Debug, PartialEq, Eq)]
pub enum PendingRecovery {
    /// The disk already holds the document's bytes: only clear the record; the record of the
    /// disk becomes those bytes.
    Finished,
    /// Merge the disk's bytes against the record's base, then write the result.
    MergeThenWrite,
    /// Peers deleted the file but it changed on disk: drop the record, the rescan shares the edit.
    KeepOutsideEdit,
    /// Write the document's file, or remove the disk file if the document has none.
    Write,
}

/// Decision of `apply_pending_writes` for a file holding `disk`, whose document holds `doc`
/// (text or binary) and whose pending record has the base `base`.
/// Mirrors `restart` in `verification/git_persist_proof/crash/model.rs`.
pub fn pending_recovery(disk: Option<&[u8]>, doc: Option<&[u8]>, base: Option<&[u8]>) -> (r:
    PendingRecovery)
    ensures
        (r == PendingRecovery::Finished) == (disk is Some && v(disk) == v(doc)),
        (r == PendingRecovery::MergeThenWrite) == (disk is Some && doc is Some && v(disk) != v(
            doc)),
        (r == PendingRecovery::KeepOutsideEdit) == (disk is Some && doc is None && v(disk) != v(
            base)),
        // no outside edit lost: a write or removal replaces only a missing file or the base,
        // the bytes the document was made from
        r == PendingRecovery::Write ==> disk is None || (doc is None && v(disk) == v(base)),
{
    match (disk, doc) {
        (Some(d), Some(c)) => if same(d, c) {
            PendingRecovery::Finished
        } else {
            PendingRecovery::MergeThenWrite
        },
        (Some(_), None) => if same_opt(disk, base) {
            PendingRecovery::Write
        } else {
            PendingRecovery::KeepOutsideEdit
        },
        (None, _) => PendingRecovery::Write,
    }
}

/// The text both the disk and the shared text come from, for a three-way merge.
#[derive(PartialEq, Eq, Debug, Clone, Copy)]
pub enum Base {
    /// The record of the disk.
    Record,
    /// Nothing: the file and the shared text were created separately.
    Empty,
}

/// How `merge_disk_content` folds bytes found on disk into the shared document. Afterwards the
/// record is the new bytes, whatever the plan.
#[derive(PartialEq, Eq, Debug, Clone, Copy)]
pub enum MergePlan {
    /// The bytes are what the daemon last saw: nothing happened outside.
    Unchanged,
    /// The bytes equal the shared text: record them, do not merge (it would apply a change twice).
    AdoptShared,
    /// Transform the outside edit (against the base) over the shared text.
    ThreeWay(Base),
    /// No base to merge against: the outside text becomes the shared text.
    TakeOutside,
    /// Not UTF-8: the file becomes binary.
    Binary,
}

/// Decision of `merge_disk_content`: the disk holds `new` (`new_is_text`: valid UTF-8), the
/// daemon's record is `record` (`record_is_text`), the shared text is `shared` (`None`: no file
/// or a binary one); `started`: the daemon runs (startup scans have no records yet).
/// Mirrors `read_merge` in `verification/daemon_proof/disk_full.rs`.
pub fn merge_plan(
    record: Option<&[u8]>,
    record_is_text: bool,
    new: &[u8],
    new_is_text: bool,
    shared: Option<&[u8]>,
    started: bool,
) -> (r: MergePlan)
    ensures
        (r == MergePlan::Unchanged) == (v(record) == Some(new@)),
        // no outside edit lost: changed bytes always reach the shared document, which they
        // replace only when it holds no text to merge them with
        r == MergePlan::AdoptShared ==> v(shared) == Some(new@) && new_is_text,
        r == MergePlan::Binary ==> v(record) != Some(new@) && !new_is_text,
        r == MergePlan::ThreeWay(Base::Record) ==> record is Some && record_is_text && shared is Some,
        r == MergePlan::ThreeWay(Base::Empty) ==> record is None && started && shared is Some
            && shared.unwrap()@.len() > 0,
        // a new file does not replace the shared text a peer made while the daemon runs
        r == MergePlan::TakeOutside ==> shared is None || (record is Some && !record_is_text) || (
        record is None && (!started || shared.unwrap()@.len() == 0)),
        r != MergePlan::Unchanged && v(record) != Some(new@) && new_is_text && shared is Some
            ==> r != MergePlan::Binary,
{
    if same_opt(record, Some(new)) {
        MergePlan::Unchanged
    } else if !new_is_text {
        MergePlan::Binary
    } else if same_opt(shared, Some(new)) {
        MergePlan::AdoptShared
    } else {
        match (record, shared) {
            (Some(_), Some(_)) if record_is_text => MergePlan::ThreeWay(Base::Record),
            (None, Some(s)) if started && s.len() > 0 => MergePlan::ThreeWay(Base::Empty),
            _ => MergePlan::TakeOutside,
        }
    }
}

/// Whether `merge_disk_content` marks the file pending before changing the document: every
/// text merge while running does (startup has no record to write a base from).
pub fn merge_marks_pending(plan: MergePlan, started: bool) -> (r: bool)
    ensures
        r == (started && plan != MergePlan::Unchanged && plan != MergePlan::Binary),
{
    started && !matches!(plan, MergePlan::Unchanged | MergePlan::Binary)
}

/// What `ensure_file_has_bytes` does with the bytes its write displaced.
#[derive(PartialEq, Eq, Debug, Clone, Copy)]
pub enum DisplacedAction {
    /// The bytes are what the daemon last saw (or an empty file nobody has seen): nothing to keep.
    Ignore,
    /// Outside bytes: merge them into the shared text, from the record (`Base::Record`), or
    /// from nothing (`Base::Empty`: the file was created outside before its watcher event).
    Merge(Base),
}

/// Decision of `ensure_file_has_bytes` after its write replaced `displaced` by its own bytes.
/// An empty file without a record may be the placeholder that opening a new file creates, and
/// merging it would replace the shared text. Afterwards the record is the written bytes.
/// Mirrors `w3` in `verification/daemon_proof/disk_full.rs`.
pub fn displaced_action(record: Option<&[u8]>, displaced: &[u8]) -> (r: DisplacedAction)
    ensures
        // no outside edit lost: only what the daemon last saw, or an unseen empty file, is ignored
        r == DisplacedAction::Ignore <==> (v(record) == Some(displaced@) || (record is None
            && displaced@.len() == 0)),
        r == DisplacedAction::Merge(Base::Record) ==> record is Some,
        r == DisplacedAction::Merge(Base::Empty) ==> record is None,
{
    match record {
        Some(b) => if same(b, displaced) {
            DisplacedAction::Ignore
        } else {
            DisplacedAction::Merge(Base::Record)
        },
        None => if displaced.len() == 0 {
            DisplacedAction::Ignore
        } else {
            DisplacedAction::Merge(Base::Empty)
        },
    }
}

/// How `remove_disk_file` treats the bytes it removed.
#[derive(PartialEq, Eq, Debug, Clone, Copy)]
pub enum RemovedAction {
    /// They are what the daemon last saw, or there is no record: the removal stands, and the
    /// record is dropped with the file.
    Delete,
    /// They differ from the record: an outside write won the race; share it and write it back.
    MergeBack,
}

/// Decision of `remove_disk_file` after it removed `removed`. Without a record the caller's
/// pre-check (`unhandled_outside_write`, `pending_recovery`) already decided.
/// Mirrors `remove_or_merge` in `verification/daemon_proof/disk_full.rs`.
pub fn removed_action(record: Option<&[u8]>, removed: &[u8]) -> (r: RemovedAction)
    ensures
        // no outside edit lost: a removal stands only for what the daemon last saw
        (r == RemovedAction::Delete) == (record is None || v(record) == Some(removed@)),
{
    match record {
        Some(b) => if same(b, removed) {
            RemovedAction::Delete
        } else {
            RemovedAction::MergeBack
        },
        None => RemovedAction::Delete,
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decisions() {
        assert_eq!(
            pending_recovery(Some(b"a"), Some(b"a"), None),
            PendingRecovery::Finished
        );
        assert_eq!(
            pending_recovery(Some(b"a"), None, Some(b"b")),
            PendingRecovery::KeepOutsideEdit
        );
        assert_eq!(
            merge_plan(None, false, b"x", true, Some(b"y"), true),
            MergePlan::ThreeWay(Base::Empty)
        );
        assert_eq!(displaced_action(None, b""), DisplacedAction::Ignore);
        assert_eq!(removed_action(Some(b"a"), b"b"), RemovedAction::MergeBack);
    }
}
