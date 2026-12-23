# Agent edits are kept alongside concurrent editor edits
(authored by agents unless marked 🧑)

🧑 request: "Add CLI support for agent edits that do not get overwritten by editor edits" and "use midas-lex and verus to prove that part's implementation is correct." (No midas-lex run is recorded; this is Verus only.)

## The situation
`teamtypev agent-edit` connects to the daemon as a short-lived editor and sends one edit with the daemon revision it has seen (`agent_edit.rs`, `agent_core::step`: `revision = state.seen`). Any other editor's edit reaches the daemon as a CRDT change; on the agent's connection it sits in `OTServer::editor_queue` until the agent confirms it. `OTServer::apply_editor_operation` (`ot.rs`) rebases the agent's op over that queue (`transform_through_operations`) and applies it to `current_content`. The same holds with the roles swapped for the other arrival order: the editor's connection has the agent's edit in its queue.

## Theorem (agent_keep.rs, `theorem_keep` and `agent_edit_keeps_both`)
Take the server state before the agent's edit arrives, the agent's op `o` (made against the text `d` the agent had confirmed), and the daemon edits `q` that the agent had not seen. Assume `o` and every op in `q` has at most one inserted run (a typed or pasted text, or a replacement), and the usual fit conditions of the existing proofs (`wf2`). Then after the real `apply_editor_operation`:
1. The daemon's text equals the text obtained when the agent's edit comes first and the editor edits are rebased over it. Neither edit is dropped or applied to the wrong text.
2. The agent's inserted text is in the daemon's text, intact, as one run.
3. For each editor edit in `q`: with the agent's edit applied first, the rebased editor edit fits, and its inserted text is in the result as one run. The agent's edit does not remove any text an editor edit inserted.
In plain words: after the daemon processes an agent edit and a concurrent editor edit, in either arrival order, the final document contains both edits' new text; neither overwrites the other, and both orders of application give the same document on one server.

`agent_edit_keeps_both` states this about the real code: it calls `OTServer::apply_editor_operation` (the corr-checked copy in `daemon_proof/panic_wired.rs`, whose ensures say the new state is the model's `srv_edit`) and proves the conclusions about `current_content` afterwards.

## Chain of trust
- `agent_keep.rs` (5 verified): the theorem, over opaque ops and the model of `panic_wired.rs`. Assumes three facts (`axiom_tr_ins`, `axiom_pad_ins`, `axiom_out_has`) about inserted text.
- `agent_keep_link.rs` (7 verified): proves those three from `daemon_proof/tp1_id.rs`, the source-checked copy of the real `operational-transform` 0.6.1 (`transform`, `retain`, `insert`, `apply`). `tp1_id.rs` gained ensures: `transform` keeps each op's inserted text (`itx`) and does not increase its number of Insert elements (`insn`); `retain`, `delete` keep them; `insert` adds `s`. Mutants that make `transform` drop an insert are rejected.
- `panic_wired.rs`: refinement of the real `OTServer` bodies (existing; corr.py guards drift). The TP1 and length axioms there are the existing ones: the length axioms are tied to the real crate by `len_link.rs`; the TP1 axiom has no fit condition and is not (`../daemon_proof/DESIGN.md`, "TP1: what is proved, what is assumed").
- `crates/teamtype/src/agent_keep_tests.rs`: tests the real `OTServer` on every pair of single-splice edits (documents up to 4 chars over {a, b, LF}; insert-only, delete-only, replacing, overlapping, adjacent; both orders): both inserted texts are in the result, and every character neither edit deleted survives in order.

## Assumptions and limits
- At most one inserted run per op. An editor edit with several inserted ranges, or a CRDT change batching several inserts, is outside the theorem (the test covers single splices only). Contiguity is why: with several runs transform may merge or move them.
- Deletions are not tracked: the proof says inserted text survives, and that the result is order independent (1), not that every untouched original character survives. The test checks the latter for single splices.
- (3) concerns the edits queued at the agent's server; whether an editor later deletes text its own earlier edit inserted is its own business.
- The theorem is about one `OTServer` (one editor connection). That the daemon's CRDT text equals that server's `current_content`, and that other editors' edits are delivered to it as `apply_crdt_change`, is the existing model (`panic_wired.rs`, `daemon_proof/DESIGN.md`), not re-proved.
- `ed_op` / `delta_op` (what an `EditorTextDelta` or `TextDelta` denotes) are opaque in `panic_wired.rs`; that the agent's `EditorTextDelta` is the op `agent_core::single_op` computes is argued in `convert_proof/` (conversion) and tested here.
- Interleavings before the barrier (daemon edits the agent learns of before it sends its edit) are handled by `agent_core` (the edit is computed on the text the daemon holds); after the barrier by this theorem.
- Same trusted base as `tp1_id.rs`: Verus, Z3, rustc, the string primitives; plus `panic_wired.rs`'s unconditional TP1 axiom (TP1 is verified in `tp1_id.rs` only for ops that fit the text).

## Run
`sh check.sh` (needs Verus, `VERUS=`): verifies both files and `tp1_id.rs`, then runs five mutants that must fail: agent op not rebased, later daemon edits not rebased (both mutate `panic_wired.rs`), a two-run agent edit allowed, `transform` dropping either side's insert. Also listed in `correspondence/verus_targets.txt` and `extra_checks.txt`. `cargo test -p teamtypev --lib agent_keep` runs the test.
