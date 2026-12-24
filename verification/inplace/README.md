# In-place Verus verification spike: position conversion
(authored by agents unless marked 🧑)

Branch `inplace-verus` (not merged; for the human to decide). It makes proof and code the same
file, so "the proof copy drifted from the code" cannot happen for the verified part.

## What changed
- `crates/teamtype/src/position_core.rs` (new): pure `from_offset` / `to_offset` over a line-start
  table (`starts: &[usize]`, `total`), written inside `verus!{}`. Plain `cargo` compiles it (the macro
  erases specs); `verus --crate-type=lib` verifies the same file.
- `types.rs`: `Position::try_from_offset` / `try_to_offset` are now thin glue: `line_starts()` scans
  the content for `\n` and builds the table; the core decides; glue turns `None` into the `bail!`
  messages. `Rope` is no longer used there.
- `crates/teamtype/Cargo.toml`: new deps `vstd`, `verus_builtin`, `verus_builtin_macros`
  (`=0.0.0-2026-09-06-0133`); `ropey` moved to `[dev-dependencies]` (same features line), used only as
  a test oracle. (`ropey` was only used by these two functions.)
- `verification/inplace/check.sh`: verifies the file in place and runs 3 mutants that must fail.

## What is proved (6 verified, 0 errors)
Given a well-formed table (`wf`: starts[0]=0, strictly increasing, last <= total):
- `from_offset`: `None` iff `off > total`; otherwise `(l, c)` with `l` the containing line (`is_line`),
  `c = off - starts[l]`, `c <= line_len`. The loop terminates; no overflow.
- `to_offset`: exactly the positions with `line` existing and `col <= bound` (line length minus the `\n`
  on non-last lines) succeed, with value `starts[line] + col <= total`; no underflow (`wf` makes
  every non-last line non-empty) and no overflow.
- `line_unique`, `offset_round_trip` (`G(F(o)) = o`, all `o <= total`), `position_round_trip`
  (`F(G(p)) = p`, all accepted `p`, unconditional).
This restates the spec of `verification/positions/refinement.rs` over the table instead of the Ropey
model, so the trusted Ropey axioms vanish for these two functions.

## Trusted / tested, not proved
- `line_starts()` (glue) builds a table satisfying `wf` and describing `content`; checked by tests only.
- `test position_vs_ropey::matches_ropey_exhaustively`: new code equals the old Rope-based code
  (same Ok/Err and values) on every string of length <= 5 over {a, LF, CR, U+2028, non-BMP} and every
  offset/line/column in range+2 (> 100k checks). Error message texts differ from Ropey's; no test
  depends on them.
- Verus, `vstd` and the Rust compiler.

## How to run
- Verify: `verification/inplace/check.sh` (env `VERUS` overrides the binary; local Verus is
  0.2026.11.02, whose `vstd` matches crates.io `=0.0.0-2026-09-06-0133`). `cargo verus` was not tried: it
  would try to verify the whole crate.
- Build/test as usual: `cargo test --locked --no-default-features -p teamtypev`.
- The `check.sh` mutants (drop the `- 1`, weaken the scan, off-by-one on `line`) are each rejected.

## Costs
See the numbers recorded in the commit message / report. Dependency tree: 7 new crates (vstd,
verus_builtin, verus_builtin_macros, verus_prettyplease, verus_state_machines_macros, verus_syn,
convert_case 0.4.0), all MIT or MIT/Apache-2.0, all in `deny.toml`'s allow list (cargo-deny not installed
here, so not run). `reuse lint` passes. `verus_syn` and the macro crates are proc-macro build-time
dependencies; `vstd` and `verus_builtin` are linked but nearly empty without `verus_keep_ghost`.
Behaviour change: `line_of_offset` is a linear scan (O(lines)) after an O(n) table build, where
Ropey did O(n) build + O(log n) lookup: same order per call (both rebuild from `&str`).

## Open problems / recommendation
- This works because the core is pure over integers. The rest of the proofs (OT, `ot.rs`,
  `editor_connection.rs`, Automerge glue) use `anyhow`, `?`, `bail!`, `Vec<OperationSeq>`, async; each
  would need a similar pure core with thin glue, which is real refactoring, one function at a time.
- The glue (`line_starts`) and the trusted library edges are still outside the proof; the differential
  test is the guard.
- CI: add the `check.sh` step only on a runner with Verus; ordinary CI is unaffected except for the
  extra dependencies' compile time.
- Recommendation: adopt for pure arithmetic cores (positions, length bookkeeping) if the extra
  dependencies and build time are acceptable; keep corr.py for the code that cannot be made pure.

See `conn.md` for the editor-session core (`conn_core.rs`, `check_conn.sh`).
