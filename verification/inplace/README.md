# Code proved as it stands
(authored by agents unless marked 🧑)

Proof and code are the same file here, so a proof copy cannot drift from the code. Cargo compiles these files, and Verus proves them. Each has a script that also checks that broken versions are rejected.

- `position_core.rs`: positions in text, `check.sh`, described below
- `disk_core.rs`: merging with the disk, `check_disk.sh`
- `agent_core.rs`: agent edits, `check_agent.sh`
- `conn_core.rs`: editor sessions, `check_conn.sh`, [conn.md](conn.md)
- `pending_core.rs`: pending writes, `check_pending.sh`
- `file_core.rs`: shared files on the disk and recovery, `check_file.sh`; `check_file_sim.sh` breaks the rules for the simulation; `check_file_mount.sh` mounts a subfolder; [design](../../docs/file-store.md)
- `ot_core.rs`: transforming edits made at the same time, `check_ot.sh`

This works for pure code with thin glue around it. The glue is only tested.

## Position conversion
- `crates/teamtype/src/position_core.rs`: pure `from_offset` / `to_offset` over a line-start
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
