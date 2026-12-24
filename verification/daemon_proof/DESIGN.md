# daemon_proof design
(authored by agents unless marked 🧑)

Goal: the daemon event loop (`daemon.rs`) stays coherent with several editors and outside writers. `DocumentActor` handles one message at a time, so races exist only between handlers and between the actor's file-system calls and other processes. Each model below covers one of these. Results and trust: DESIGN.md. `./check.sh` reruns all.

- `daemon_proof.rs` (editor side). State `M`: CRDT text (or non-text) plus, per editor, the `../concurrency` world (OT server, buffer, two channels). Steps: peer/disk change broadcast, editor edit forwarded, open (incl. reopen of an owned file), close, invalidate, multi-path product. Invariant `inv_m`: every owner's server text == CRDT text. `conc.rs` is the imported one-editor proof.
- `panic_proof.rs` (length side). On `conc.rs`'s `inv`, which includes "every queued op fits the text it meets". Shows the ops reaching `apply_delta_to_doc`, `apply_crdt_change` and `merge_disk_content`'s `.expect`s fit.
- `disk_proof.rs` (one existing file). The write routine as steps W0 (read+merge) .. W4 (loop check), outside writes and watcher events interleaved anywhere. Invariant: no queued event => `disk_content` == disk; idle => `disk_content` == CRDT text.
- `disk_full.rs` (one file, full lifecycle). Adds creation/removal (`Option`s), editor ownership, failed writes, Git deferral, and ghost `lost` (an outside write displaced at W3 without being merged). Texts are opaque ints; merging is uninterpreted except `axiom_merge_clean`.
- `tp1_id.rs`: operational-transform 0.6.1 copy; proves TP1 for it (below) and `axiom_merge_clean` from the crate code.
- `len_link.rs`, `ot_glue_link.rs`: tie the OT facts other proofs assume to `tp1_id.rs` (below).
- `pending_copy.rs` (the pending-write record of one file and its copy on disk, whose writes can fail). Theorem: whenever the daemon dies, a restart merges the file from exactly the base the saved document has merged up to, or, without a copy, the saved document has nothing the file lacks. Negatives: saving while the copy is unwritten; forgetting a failed clearing of the record (the fault that seed 28365 of the any-point world found). Each negative also verifies a reachable state that breaks the theorem.
- `git_queue.rs`: the order of forwarded Git jobs (`git_queue.rs` of the crate, the worker in `git_forward.rs`). Invariant: ended + running + waiting jobs are the arrived ones in order, at most 32 wait, idle means nothing waits, no deferral and no Git; a Git that runs belongs to the running job, and `End` (release of the deferral, next job starts) is enabled only when that Git is gone (`git_alive` false; `Spawn` and `Reap` set and clear it). Negatives: `negative/git_queue_end_while_git_runs.rs` (an ending while Git runs: the panic path before `stop_group`, where the next job's Git starts beside the old one) and `negative/git_queue_panic_strands_waiting.rs` (the older worker: its supervisor did release the deferral after a panic, what was lost was the queue and its waiting jobs). Not proved: that every ending of a job's task takes `End` (assumed; the tests of `git_forward.rs` check the panic and early-error paths); that `Reap` happens before `End` (the model has no process: `git_alive` is a flag, and `stop_group` failing to kill the group is not modeled); liveness (that a job ends, or that a waiting job runs). The worker's use of the queue, and the actor's deferral, are checked by `git_world_tests.rs` and `git_job_world_tests.rs`.
- `negative/`: each file is a model with one fault; each must fail.

## TP1: what is proved, what is assumed
**TP1 says that both sides agree, not that they keep anything: a merge that deletes everything satisfies it.** That nothing typed is lost is a separate statement, below.

TP1: two edits of one text, each transformed against the other, give the same text in either order. Every other statement about TP1 in `verification/` defers to this section.
- the crate: `tp1_id.rs` (`transform`'s ensures "convergence of the real transform"; `tp1`) and `../round2_tp1/tp1.rs` prove TP1 for the corr-checked copy of operational-transform 0.6.1, for well-formed ops of equal base length on a text of exactly that length, lengths up to 2^62 characters.
- the real daemon code: `crates/teamtype/src/ot_core.rs` (verified in place, `../inplace/check_ot.sh`) assumes `axiom_tp1` for ops that fit the text and trusts the `OtOp` glue of `ot.rs`, which pads the shorter op and keeps the text's tail. `ot_glue_link.rs` proves that corr-checked copies of that glue (`fits_in`, `apply`, `force_apply`, `transform`, `copy`) meet the `OtOp` contract and `axiom_tp1`: no panic is reached, TP1 holds on the whole text, the transformed ops fit. Its `tp1_glue` is the equality the test `tp1_axiom_holds_for_fitting_ops` of `ot.rs` asserts, for all well-formed fitting ops within the length bound below. `check_ot_glue.sh` reruns it with six mutants that Verus must reject.
- nothing typed is lost, for one pair of edits: `tp1_glue` also proves that all characters either edit inserts are in the common result, in order. `transform` proves why: each adjusted edit inserts exactly what the original did, and deletes no more characters than it did. The second part stops one copy from standing for the same word typed by both. Mutant `negative/ot_glue_deletes_all.rs.txt` (a merge that deletes both edits, written by an independent tester; accepted before Dec 24 2026) is rejected by these statements only. Not proved:
    - where in the result the typed text stands, or that a run of it stays in one piece (`../agent_keep` proves the latter for edits with one inserted run)
    - that the deleted characters are the ones the person deleted, only that there are no more of them
    - the same for a whole session: `theorem_quiescent_agreement` of `ot_core.rs` says that all agree, and nothing about loss
- not read by Verus at all: the rest of `ot.rs` around the core. A daemon that never passes an edit on to the document or the editor (`apply_crdt_change`, `apply_editor_operation`, `deltas_for_editor`), or skips the core, still verifies. Only the tests of the crate check that code.
- read by a person, not machine-checked, between `ot_core.rs` and `ot_glue_link.rs`:
    - `ot_core.rs`'s `int` ops and uninterpreted `fits`, `ap`, `tr_my`, `tr_their` stand for `OperationSeq`, `fits_s`, `ap_s` and the glue's `transform`; the statements have the same shape.
    - `tr_my`, `tr_their` depend on the two ops only: `ot_glue_link.rs` states TP1 per ghost text `d`, which is erased before the code runs.
    - `axiom_tp1` lacks two conditions of the proof: ops are well formed (every constructor in `tp1_id.rs` keeps `wf`), and text length plus both ops' target lengths is at most 2^60.
    - `.clone()`, which is all that `OtOp::copy` calls, is the derived `Clone` (`clone_seq`, not corr-checked).
    - `tp1_id.rs`'s trusted items: five string primitives, the panic stub (`requires false`), and `usize` being 64 bits.
- the older models (`../concurrency`, `../protocol`, `../replace_proof`, `../liveness_proof`, `../editor_proof`, `../editor_conn_proof`, `panic_wired.rs`) each assume `axiom_tp1` only for two ops of equal base length within the text, and `axiom_pad` only for padding within the text. Until Dec 23 2026 they assumed both with no condition, which the real crate does not satisfy (`transform` returns Err on unequal base lengths, `apply` on a text shorter than the op). Their invariants now carry "every queued or pending op fits the text it meets", and steps that take an op from outside require that it fits. Assumed for that, about code outside the OT crate: a successful `try_from_rev_ed_delta` yields an op within the content it converted against (`../concurrency`, `../protocol`, `../replace_proof`, as `../editor_conn_proof` and `panic_wired.rs` already did); `../replace_proof`'s `axiom_enc` (a replace delta has base length `i + n`) and `axiom_idop` (the empty delta fits any text). `../editor_proof`'s former `axiom_transform_fits` is now proved (`lemma_tt`).
- `len_link.rs` proves those two conditional rules (`tr_tp1`, `pad_ap`) and the three length axioms for the crate copy, read against the models' `int` ops as above (`ap` = `ap_s`, `pad` = `retain`, `tr_my`/`tr_their` = `transform`); `check_ot_glue.sh` reruns it with two mutants.

## Which model step is tied to which real code (checked by `correspondence/corr.py`)
`daemon_proof.rs` steps (all on one file; handlers atomic):
- `bcast` and `from_editor`: `EditorConnection::{message_from_inside, message_from_editor}` and `DocumentActor::send_disk_edits` in `panic_wired.rs` are copies whose differences from the source were reviewed (goldens in `correspondence/golden/`).
- not tied to today's code: `OTServer::{new, apply_crdt_change, apply_editor_operation, deltas_for_editor}` and `transform_through_operations` in `../concurrency`, `../protocol`, `../replace_proof`, `../round2_deltas`, `../editor_conn_proof` and `panic_wired.rs` are the server as it was before `ot_core.rs`, marked "formerly corr" and not compared any more. The real bookkeeping is verified in place in `ot_core.rs`; that it does what the old copies do is not proved.
- `open` and the editor-side `Edit`: `DocumentActor::process_component_message` (Open and Edit branches) in `../editor_conn_proof`.
- `close`/`invalidate`/`set_other`: `EditorConnection::{owns, invalidate_file}` and `DocumentActor::remove_file` (same files).
- not checked textually: the claim that a handler is atomic (it holds `&mut self` and `handle_message` flushes `disk_edits` on every path), and the mapping of a sync message to `bcast` ops (`PatchEffect` to `file_deltas`, trusted; see `../boundary_proof`).

`disk_full.rs` transitions:
- tied by pure decisions extracted from `daemon.rs`: `merge_plan` (`read_merge`), `displaced_action` (W3 merge), `removed_action` (`remove_or_merge`), plus `pending_recovery` in `../git_persist_proof/crash/model.rs`; each has a lemma linking it to the model's step.
- a write (`write_file_now`) first looks at the disk only for a file the daemon has a record of; watcher events and rescans (also the one in `finish_git`) look whatever the record. `example_peer_creates_a_file`: a file that neither the document nor the disk had arrives from a peer and is written; negative `full_write_looks_without_record.rs` (a look whatever the record takes the missing file for a deleted one and deletes the peer's file).
- found by reading the model against the code, not by a checker: the model always read a missing file as deleted, while the code's test for "missing" never matched (it compared the wrong error type), and the model deleted every file a peer created. Both are fixed; neither is tied textually.
- not tied textually: the step order inside `try_write_file`, `finish_git`, `retry_removals` and the watcher event bookkeeping (`n`); those are checked by the randomized tests in `daemon_race_tests.rs` and `daemon_save_tests.rs`.

## Simulation: faults at every point of disk access
- every disk access of the daemon actor goes through `sandbox.rs` and passes points (`sandbox::Point`)
    - `Change`: before a change of the disk
    - `Mid`: between the system calls of one change (staged file written, exchange done, bytes read back, cleanup)
    - `Look`: before a read, an existence check, a directory listing
- `sandbox::fault` (test only) arms one fault at the n-th point under a directory
    - `Fail`: that access returns an error (looks never fail: a failure due at a look happens at the next change)
    - `Crash`: that and every later change fails; what the dead process would have cleaned up stays on disk
    - `Outside`: another program changes the disk right there (the world inserts one fresh character into the shared file)
- worlds in `daemon_race_tests.rs`: `no_edit_is_lost_at_any_point_of_disk_access` (file exists) and `..._when_peers_create_the_file`
    - oracle: every inserted character is in every peer's final text exactly once
    - a killed daemon's restart may be killed again at any point of its recovery
    - re-run one seed: `RACE_SEED=n cargo test seed_of_the_any_point_world`; `RACE_DEBUG=1` prints where each fault fired
- not simulated
    - power loss: nothing is synced to stable storage, so the guarantees are for the death of the process, not of the machine
    - failing looks (a read error); one known consequence: if the daemon's read of a file fails right after an editor opened it and the document does not have the file, the file is merged from nothing as before, and text can be there twice
    - the disk is the real file system, not a model: names of staged files are random
