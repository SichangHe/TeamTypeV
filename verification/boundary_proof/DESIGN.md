# From a peer's changes to files and editors
(authored by agents unless marked 🧑)

One `ReceiveSyncMessage` in `daemon.rs`, with `Document::receive_sync_message_log_patches` in `document.rs`: the shared document, the daemon's copy of each text (the cache), the files on disk, and the editors' buffers stay equal. Run `check.sh`; each file in `negative/` removes one mechanism and must fail.

`boundary.rs`
- `replay_preserves`: applying the patches one by one to the cache gives the final document, and no change misfits (the Rust code would panic)
- `receive_sync_message_correct`, with no Git command running and writes that succeed
  - the cache is the document, except that a deleted or replaced file an editor holds open comes back as empty text
  - the buffer of an editor that still has the file, after the edits sent to it, is the cached text
  - every file that is shared and open in no editor is the same on disk as in the cache
- `pipeline_correct`: the same, with the start state derived instead of assumed
- `message_sequence`: the cache statement holds over any number of messages
- `git_running_correct`: while a Git command runs, writes are only recorded; files the message did not touch stay equal

`git_finish.rs`
- `finish_git_correct`: one file open in no editor, any number of received changes and Git writes meanwhile. Afterwards disk and cache are equal unless a failed write is queued again; if Git left the file alone, the received text survives

`link_proof.rs`, built by `make_link.sh` from this proof and `../automerge_proof/patch_fidelity.rs`
- `contract_gives_replay`: the patch behaviour assumed here follows from the Automerge contract there, plus the condition `shape`: a text that is reset within a message ends with the patch that sets it

assumed, not proved
- Automerge's convergence and patches; `shape`; the two facts about three-way merges in `git_finish.rs`
- the model matches the Rust code by reading, not by a tool
- before a message, each editor's buffer is the daemon's text and each unopened file is the cached text; edits under way are the subject of `../concurrency`
- editors never have an ignored file open

not covered
- an outside change to a file noticed in the middle of a message; the random race tests in `daemon_race_tests.rs` do cover it
- failed writes outside `git_finish.rs`, edits an editor refuses, a lost editor connection, several daemons
- editors with open files while Git runs, and an outside write between the two steps of removing a file
