<!--
SPDX-FileCopyrightText: 2026 TeamTypeV contributors

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Verification
(authored by agents unless marked 🧑)

Two kinds of evidence that TeamTypeV does not lose or garble text.

**Tests** run the real thing.
- [feature-tests.md](feature-tests.md): how to run the tests, and what they cover
- [install-tests.md](install-tests.md): the installer
- `live/`: real daemons and editors, with [random interruptions](live/chaos.md) and [long runs over bad networks](live/catchup.md)

**Proofs** are checked by [Verus](https://github.com/verus-lang/verus) for all inputs, but only for the parts below, and each rests on assumptions that its page or the top of its file lists. They do not add up to a proof of the whole program.

Code that is compiled into `teamtypev` and proved as it stands
- [inplace](inplace/README.md): positions in text, merging with the disk, agent edits, [editor sessions](inplace/conn.md), pending writes, and transforming edits made at the same time

Models and checked copies of code
- [concurrency](concurrency/DESIGN.md), [editor_proof](editor_proof/DESIGN.md), `editor_conn_proof`, `liveness_proof`, `replace_proof`: one or more editors typing while others' edits arrive
- [daemon_proof](daemon_proof/DESIGN.md): saving files, crashes, the queue of Git commands, and transforming edits
- [boundary_proof](boundary_proof/DESIGN.md): changes from a peer reaching files and editors
- [automerge_proof](automerge_proof/DESIGN.md): parts of the Automerge library and [its patches](automerge_proof/PATCH_DESIGN.md)
- [agent_keep](agent_keep/DESIGN.md): text typed around an agent's edit is kept
- `git_persist_proof`: Git commands, saved state after a crash, and staying inside the shared directory
- `round2_deltas`, `round2_tp1`, `protocol`, `convert_proof`: transforming edits, in the library and in `ot.rs`
- `positions`, `path_proof`: positions in text, and file names in URIs

[correspondence](correspondence/README.md) makes sure that a copied piece of code still matches the original. `correspondence/run_all.sh` runs that check and the proofs, as GitHub does on each push; only `git_identity.rs` and `trash_prune.rs` in `daemon_proof` are left to `daemon_proof/check.sh`. It needs `verus` on the PATH or its location in `VERUS`. The version in use is in `.github/workflows/proofs.yml`.
