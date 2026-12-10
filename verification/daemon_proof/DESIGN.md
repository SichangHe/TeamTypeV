# daemon_proof design
(authored by agents unless marked 🧑)

Goal: the daemon event loop (`daemon.rs`) stays coherent with several editors and outside writers. `DocumentActor` handles one message at a time, so races exist only between handlers and between the actor's file-system calls and other processes. Each model below covers one of these. Results and trust: DESIGN.md. `./check.sh` reruns all.

- `daemon_proof.rs` (editor side). State `M`: CRDT text (or non-text) plus, per editor, the `../concurrency` world (OT server, buffer, two channels). Steps: peer/disk change broadcast, editor edit forwarded, open (incl. reopen of an owned file), close, invalidate, multi-path product. Invariant `inv_m`: every owner's server text == CRDT text. `conc.rs` is the imported one-editor proof.
- `panic_proof.rs` (length side). `inv2` adds "every queued op fits the text it meets". Shows the ops reaching `apply_delta_to_doc`, `apply_crdt_change` and `merge_disk_content`'s `.expect`s fit.
- `disk_proof.rs` (one existing file). The write routine as steps W0 (read+merge) .. W4 (loop check), outside writes and watcher events interleaved anywhere. Invariant: no queued event => `disk_content` == disk; idle => `disk_content` == CRDT text.
- `disk_full.rs` (one file, full lifecycle). Adds creation/removal (`Option`s), editor ownership, failed writes, Git deferral, and ghost `lost` (an outside write displaced at W3 without being merged). Texts are opaque ints; merging is uninterpreted except `axiom_merge_clean`.
- `tp1_id.rs`: operational-transform 0.6.1 copy; proves `axiom_merge_clean` from the crate code.
- `pending_copy.rs` (the pending-write record of one file and its copy on disk, whose writes can fail). Theorem: whenever the daemon dies, a restart merges the file from exactly the base the saved document has merged up to, or, without a copy, the saved document has nothing the file lacks. Negatives: saving while the copy is unwritten; forgetting a failed clearing of the record (the fault that seed 28365 of the any-point world found). Each negative also verifies a reachable state that breaks the theorem.
- `git_queue.rs`: the order of forwarded Git jobs (`git_queue.rs` of the crate, the worker in `git_forward.rs`). Invariant: ended + running + waiting jobs are the arrived ones in order, at most 32 wait, idle means nothing waits, no deferral and no Git; a Git that runs belongs to the running job, and `End` (release of the deferral, next job starts) is enabled only when that Git is gone (`git_alive` false; `Spawn` and `Reap` set and clear it). Negatives: `negative/git_queue_end_while_git_runs.rs` (an ending while Git runs: the panic path before `stop_group`, where the next job's Git starts beside the old one) and `negative/git_queue_panic_strands_waiting.rs` (the older worker: its supervisor did release the deferral after a panic, what was lost was the queue and its waiting jobs). Not proved: that every ending of a job's task takes `End` (assumed; the tests of `git_forward.rs` check the panic and early-error paths); that `Reap` happens before `End` (the model has no process: `git_alive` is a flag, and `stop_group` failing to kill the group is not modeled); liveness (that a job ends, or that a waiting job runs). The worker's use of the queue, and the actor's deferral, are checked by `git_world_tests.rs` and `git_job_world_tests.rs`.
- `negative/`: each file is a model with one fault; each must fail.

## Which model step is tied to which real code (checked by `correspondence/corr.py`)
`daemon_proof.rs` steps (all on one file; handlers atomic):
- `bcast` and `from_editor`: `OTServer::apply_crdt_change`, `OTServer::apply_editor_operation`, `OTServer::deltas_for_editor`, `transform_through_operations` and `EditorConnection::{message_from_inside, message_from_editor}` are textual copies (goldens in `correspondence/golden/`) in `../concurrency` and `panic_wired.rs`; `DocumentActor::send_disk_edits` in `panic_wired.rs`.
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
