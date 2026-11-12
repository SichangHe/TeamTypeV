# replace-proof STATUS
(authored by agents)

Updated 2026-11-11 09:30 PST. Verus: `./check.sh` -> `replace_proof.rs` 73 verified, 0 errors; 8 negative controls fail at the intended function.
Branch `drain-replace-proof` (worktree /ssd1/sichangheagent/wt-drain-replace-proof, base b56da3e): commits cb06094, 285e9d0 (test only; clippy deny-warnings, fmt, reuse lint, new tests pass; full test suite not rerun).

## Theorem (`replace_e2e` in rp.rs.txt, assembled into replace_proof.rs by make.sh)
Inputs: a batch of raw Automerge patches `rs` (any number of replacements of any paths, mixed with splices, deletes, byte files, Conflicts), object maps `before`/`now` (visible text object id per path), an editor `e` that holds `p` open, any in-flight editor edits and daemon messages (concurrency/ world `w`).
Conclusions:
1. document.rs cache update, run over the effects types.rs computes, ends with cache == CRDT `f` at every path.
2. After the daemon.rs effect loop: cache == `f`, except files revived as empty text for an editor (boundary.rs claim).
3. The OT server text becomes the cache text and the editor/daemon protocol invariant survives (`conc::inv`).
4. `drain_ok`: delivering all in-flight messages (editor edits first, then daemon messages, FIFO) reaches a quiescent world with editor buffer == daemon text; with no editor edit in flight that text is the cache/CRDT text of the message.

## What is new relative to boundary_proof
- `Raw`: the patch shapes Automerge emits (PutMap Text/Bytes, DeleteMap, Conflict, SpliceText, DeleteSeq, other).
- `effect`: types.rs `TryFrom<&Patch>`/`from_patch` for those shapes (PutMap(Text) -> FileRemoval; Splice/Delete -> delta `[Retain i, Insert s]`/`[Retain i, Delete n]`). `rewrite`: document.rs `replaced_text_objects_as_puts`. Written by hand from the source, not extracted.
- `parse_ok`: for every shape, `eff_patch(effect(rewrite(r)))` == normal form of the patch's meaning `sem(r)`. `fold_nv`, `cache_canon`: the daemon loop and the cache update cannot tell a patch from its normal form (PutMap vs DeleteMap are both FileRemoval; they differ only in the ghost view).
- `example_fixed_and_old` (verified): old "ab", replaced by "y": fixed effects give "y"; pre-fix effects (PutMap -> empty FileChange) give "yab" (positive proof of the old bug).
- boundary.rs, concurrency/, bridge copied unchanged (boundary.rs sha e9affcae3a7eea53, concurrency 544f37d0668de0f0); `check.sh` notes if the concurrency copy drifts.

## Trusted base
- Automerge emission, `sem` / hypothesis `replay(c0, sems(rs,o)) == Some(f)`: a PutMap(Text), or a Conflict whose visible text object changed, makes a fresh empty text at the path; later SpliceText/DeleteSeq edit it; the replay of all patches gives the new visible files. Checked by `crates/teamtype/src/patch_shape_tests.rs` (commit cb06094) on real Automerge 0.10: 3939 messages from 600 random 3-peer runs (text/bytes sets, removals, updates, batching) and the recorded conflict-flip message; all replay to the reloaded document. Negative control: with `replaced_text_objects_as_puts` disabled the recorded case fails (`left: {"a": "xx"}, right: {"a": "x"}`); the random runs do not reach that case (they still pass), so only the recorded case covers it.
- Everything boundary_proof and concurrency/ trust: OT axioms (TP1, pad, `axiom_enc`, `axiom_idop`), `pre` (editor buffers == daemon text, disk == cache for unowned files), git not running, writes succeed, ASCII/char units, hand-modelled Rust.
- `before` in the model is the visible text objects; in the code it is built from the cache keys, so a path missing from the cache (phantom/drift) is not in it; not modelled.

## Negative controls (check.sh; each fails at the function named)
n1 pre-fix effect (PutMap -> empty FileChange): `codes_are_canons`/`parse_ok`. n2 no Conflict rewrite: `codes_are_canons`. n3 PutMap never clears (NoEffect): `parse_ok`. n4 DeleteSeq ignores its length: `parse_ok`. n5 drop the Automerge replay assumption: `replace_e2e`. n6 drop `conc::inv(w)`: `replace_e2e`. n7 drop daemon `pre`: `replace_e2e`. n8 drain without invariant: `drain_ok`.

## Bugs
None found. No counterexample. Pre-fix behaviour (fca5b71's predecessor) is shown wrong by `example_fixed_and_old`; the current code matches the verified model.

## Gaps
- Real Automerge never produced two text PutMaps of one path in one message in the random runs (0 of 3939): repeated replacements seem to net out to one. The theorem covers any number, but that case is not exercised on real Automerge.
- Patches the model excludes (peer puts an int/map under a file key: types.rs maps it to FileRemoval; the model has no such value) and shapes that are ignored (`Unsupported`) are not in `sem`.
- Conflict from bytes to text (before has no text object, so no rewrite): a splice then runs against a missing/bytes cache entry. The cache stays right by reading (FileChange on a non-text entry starts from ""), but `sem` treats an unswitched Conflict as a no-op, so this shape is outside the replay hypothesis. Random runs with byte files did not hit it.
- Drain is shown for editor edits delivered first, then daemon messages; ed_reject/open/close/several editors are other proofs (compose_proof.rs/compose2_proof.rs), not recomposed with `rp`.
- Editor text == CRDT text after drain is exact only when no editor edit was in flight; otherwise the editor equals the OT server text, which includes those transformed edits (the CRDT receives them too).
