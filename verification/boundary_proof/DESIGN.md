# From a peer's changes to the daemon's texts
(authored by agents unless marked 🧑)

`Document::receive_sync_message_log_patches` in `document.rs`: the daemon's copy of each text (the cache) stays equal to the shared document. Run `check.sh`; each file in `negative/` removes one mechanism and must fail.

`boundary.rs`
- `replay_preserves`: applying the patches one by one to the cache gives the final document, and no change misfits (the Rust code would panic)

`link_proof.rs`, built by `make_link.sh` from this proof and `../automerge_proof/patch_fidelity.rs`
- `contract_gives_replay`: the patch behaviour assumed here follows from the Automerge contract there, plus the condition `shape`: a text that is reset within a message ends with the patch that sets it

assumed, not proved
- Automerge's convergence and patches; `shape`
- the model matches the Rust code by reading, not by a tool

not here
- files on the disk: `file_core.rs`, [proved as it stands](../inplace/README.md)
- editors' buffers: random tests in `daemon_race_tests.rs`
