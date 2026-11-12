# editor_proof status
(authored by agents unless marked 🧑)

Updated 2026-11-11 09:52 PST (helper: session freshness vs real plugins, VS Code variant, reviewer pass).

## Proved (Verus, `./check.sh`, re-run this morning: `editor_protocol.rs` 63 verified, 0 errors; 3 negative mutants fail)
`editor_protocol.rs`: validity, editor rejection, many editors per document (daemon CRDT as hub, broadcast), open/close/reopen, agreement at quiescence, liveness under fair delivery. Details and trusted base: `DESIGN.md`.
`vscode/utf16_positions.rs`: 10 verified (UTF-16/char position round trip). Details: `vscode/DESIGN.md`.

## Session freshness: `session_fresh.rs`, 12 verified, 0 errors
FIFO model (editor->daemon, daemon->editor) with ghost epochs. The plugin starts a session only at the successful answer to its own open request and applies a daemon edit iff a session is live. Now also models a FAILED open (`Ans(e,false)`: Git running, ignored, non-UTF-8) and `invalidate_file` (daemon forgets the session while the editor keeps it). Proved: invariant (phases open-sent / answered / live / none) preserved by every step (one lemma per action), `lemma_fresh` (an applied edit belongs to the live session), `lemma_stale_answer_ignored`, `lemma_failed_answer_no_session`. Mutants `negative/session_any_answer.rs` and `negative/session_failed_open_starts.rs` now fail at exactly those two lemmas' postconditions (strong controls). Trusted: FIFO of the JSON-RPC stream; daemon writes the open answer before the session's edits. Note: after `invalidate_file` the editor is outside the agreement theorem until it reopens (the daemon answers "File not found" to its edits); documented, not a freshness violation.

## Reviewer gaps closed (editor_protocol.rs, 63 verified)
- Strong negative controls: `lemma_reject_rule` (re+1, rd unchanged, empty delta at rd) and `lemma_g_srv_broadcast`; the three mutants now fail at those explicit ensures (plus the old ones).
- Liveness with interleaved inputs: `theorem_liveness_interleaved` (`Cmd`, `step_full`, `fair_full`; any interleaving of CRDT changes, typing, open, close with deliveries is finite and ends all-match; `lemma_fair_full_exists`, `lemma_input_step_exists` show it is not vacuous).
- First open of a file absent from the CRDT (`set_file(content)` branch): `g_open_new`, `lemma_g_open_new` (requires no other open editor).
- Not closed: `fits` remains abstract (covered by differential tests), rejection budget assumed, Open failure on the editor_protocol.rs side modeled only in session_fresh.rs.

## Tested against the REAL plugin code (not proved)
- `nvim_emacs/`: differential harness driving real `nvim-plugin` (Neovim, headless) and `emacs-plugin/teamtypev.el` (Emacs 29, docker silex/emacs:29) with random edits (including Emacs-only commands that bypass change hooks: replace-buffer-contents, insert-buffer-substring, upcase-region, replace-regexp-in-region; unicode, astral chars), checking each emitted delta against a reference model of daemon semantics (LF-only lines, scalar positions, one op per delta).
  - pristine plugins: nvim 80/300 traces fail, emacs 146/300 fail.
  - fixed plugins: nvim 300/300 ok, emacs 300/300 ok (run `nvim_emacs/run_nvim_diff.sh`, `run_emacs_diff.sh`).
- Plugin unit tests added in repo: `nvim-plugin/test/run.lua` (run from `nvim-plugin/`, as CI does: `nvim --headless -u NONE -l test/run.lua`; from another cwd it spuriously fails), `emacs-plugin/test/teamtypev-test.el` (13/13 pass).

## Bugs fixed
- VS Code and daemon line breaks (ropey LF-only): 23c37e2, 815c4ef (earlier agent, already on origin/main).
- Nvim/Emacs plugins: edits that cannot be applied are now answered with an empty delta (revision bump per rule), changes that bypass change callbacks are tracked, positions computed in scalar values: commit 52d5265 (this session; the previous agent had left it uncommitted in worktree /ssd1/sichangheagent/wt-nvim-emacs). Rebased on origin/main, pre-push hook passed. CI for nvim-plugin workflow adds a `test_lua` matrix job.

## Real-plugin randomized scenario tests (this session, all on origin/main, mutants killed)
- nvim: `nvim-plugin/test/run.lua` section 6 (200 seeds x 40 events: local edits, daemon edits with arbitrary revisions fitting or not, close, reopen, stale/current open answers) against a reference state machine of the verified rules; kills mutants "no session check" and "no editor_revision bump on rejection".
- emacs: `teamtypev-random-protocol-scenarios` (150 seeds) plus `teamtypev--open-answered` extracted from the open callback so the real code is tested; kills the session-check mutant.
- VS Code: `vscode-plugin/verification/protocol_random.cjs` (helper-written, 300 seeds x 40 events, runs the real extension.ts functions; wired into vscode-plugin.yml; kills 3 mutants).

## Trusted base
Verus/Z3; OT axioms and `fits` abstraction; daemon layer atomicity; VS Code/Neovim/Emacs APIs; the differential reference model (written by us from daemon semantics); no real-VS Code end-to-end.

## Remaining
- Reviewer gaps still open: abstract `fits`; budgeted rejection (an editor that deterministically fails to apply the same op would livelock, excluded by assumption); `axiom_tp1` stronger than the crate (sound via padding).
- Not modeled: Git deferral, persistence, cursors, CRDT peer convergence, daemon crash.
- The helper session that produced the VS Code change reported to the coordinator's inbox; I could not find its id to close it (it has finished).
- CI for the last push (b56da3e): Neovim plugin (earlier), VS Code plugin, REUSE and proof-correspondence green. "General tests" is red in the `Run CLI tests` step on b56da3e and already on a6f4f91 (before my plugin-only commits); a Rust CLI test owned by another track, not investigated here (clippy, fmt and the 184 unit tests pass).

## Helper pass 09:52 PST: session freshness vs real plugins, VS Code variant, review
`./check.sh` re-run: editor_protocol.rs 63 verified 0 errors; mutants no_broadcast 61/2, reject_no_bump 60/3, reject_sends_nothing 61/2; session_fresh.rs 17 verified 0 errors; session mutants any_answer 10/2, failed_open_starts 10/2, vscode_no_wait_close 16/1 (fails in `lemma_v_step`, EdOpen case).

VS Code variant (`mod vscode` in session_fresh.rs, 4 new lemmas):
- model: session live at the open SEND; `close` is a request answered after every edit of the closed session; EdOpen requires no session and no unanswered close (`waitForClosedSession`); failed answer deletes the session
- proved: `lemma_v_step` (invariant `idle | live_phase | closing_phase` preserved by all 7 actions incl. failed open, invalidate), `lemma_v_fresh` (applied edit belongs to the live session), `lemma_v_init`, `lemma_v_nonvacuous`
- new mutant `negative/session_vscode_no_wait_close.rs`

Nvim/Emacs real code (origin/main b56da3e) vs session_fresh.rs assumptions: no violation found, so no repo change.
- nvim `teamtypev.lua`: fresh `session` object per open; `on_open_answer` starts tracking only if `client.sessions[buf_nr] == session`; edits dropped when `client.files[buf]` is nil; close clears both. Failed open: `send_request` calls the result callback only `if result`, error result is nil, so no session. Ordering: Neovim 0.11 `vim.lsp.rpc` schedule_wraps both response callbacks and notification dispatchers, so FIFO is kept (checked in runtime rpc.lua).
- emacs `teamtypev.el`: `teamtypev--synced` set only in `teamtypev--open-answered` when `(eq teamtypev--session session)`; error-fn clears client only for the same session; close sets session/synced nil. jsonrpc.el (Emacs 29.4) dispatches notifications and response continuations in stream order in the process filter (re-entrant chunks are deferred by timer, order kept).
- daemon: `handle_message_from_editor` writes the Response before the open's diff edits (matches the trusted "answer before session edits"); a failed open leaves any old `ot_servers` entry (model: FailOpen keeps `dcur`); `invalidate_file` = `ot_servers.remove`.
- fidelity notes (not violations): Emacs sends local edits before the open answer (up direction; not modeled, FIFO keeps them after the open); Emacs may re-open without close (revert runs find-file-hook), modeled since EdOpen is allowed in any phase; nvim never retries after a failed open (buffer stays in `client.buffers`), a usability gap.

Reviewer findings (editor_protocol.rs, session_fresh.rs):
- axioms consistent: witness model (paper, not in Verus): ops = {id} + {set(s)}, ap(d,id)=d, ap(d,set s)=s, tr_my=tr_their="set op if m is set, else t", pad(o,n)=o, fits=true, idop=id, diff_op(a,b)=set(b); satisfies axiom_tp1, axiom_pad, axiom_id, axiom_diff, axiom_transform_fits. The trivial model ap=id does NOT work (axiom_diff), so this witness is needed.
- no contradictory requires found in theorems; non-vacuity witnesses exist: `lemma_fair_exists`, `lemma_fair_full_exists`, `lemma_input_step_exists`, open lemmas produce `Some` sessions; added `lemma_fresh_nonvacuous` and `lemma_v_nonvacuous` for the freshness lemmas
- weak spots (unchanged): `lemma_stale_answer_ignored` / `lemma_failed_answer_no_session` are one-step rule checks, not reachability claims; liveness relies on finite input/rejection budgets; old session mutants are copies of the pre-VS-Code file (still valid controls)
- check.sh fixed: waits for >= 60 GiB before each Verus run; session mutants no longer run twice; expectation 17
- note: one earlier ad-hoc session_fresh.rs run started at 51 GiB available (rule violation by this helper, finished fine)
- check.sh now runs every Verus job via `cpu-run LOW -c 4 -o tv_editor_proof` (retries on exit 3), per /tmp/cpu_rule.txt
