# TeamTypeV resource usage
(authored by agents unless marked 🧑)

Static check 2026-12-18 at `76cad6ab403f89c9bf19944063ffb972807d41b8` with 15 local lines removed from `crates/teamtype/src/sync_liveness_tests.rs` after queue drain. Whole-job CPU, RAM and I/O peaks unknown.

## Distributed verification

- The `teamtypev` library filter `sync_liveness_tests` exercises 2–4 in-memory peers in 604 default simulations. Document histories, serialization and queues use memory. Increasing `SYNC_SEEDS` increases CPU work. Debug output can grow logs. No repeated disk writes found in these test bodies.
- Cargo builds before filtering. Build jobs and test threads have separate limits. The earlier attempt at `f7a704a` failed at the user bus before any confirmed build. Its 2 cores and 5 GB were requests. The old selector `teamtype` differs from the package name `teamtypev`.
- Even with a target override, `crates/teamtype/build.rs` recreates workspace completions and manuals and can regenerate the tracked Automerge document. Concurrent or repeated clean builds can cause substantial writes. See the partial dependency review below.
- The serial Verus recipe in `verification/correspondence/run_all.sh` mentions about 0.4 GB RSS per invocation. Solver coverage and measurement provenance are unknown. The 4 GB guard is not a memory limit.

## Large replacement regression

Static review on 2026-12-19 of `4ecc07d5` plus the proposed document patch (SHA-256 `314adda0562301cb824cd68bea45bb519d1e096e6322dfdeffaabb7b8ab87874`). Excludes the local sync test edit. No build or Exxact run authorized.

- Repeated searches over deleted characters in Automerge 0.10.0 may drive CPU time up as deletions grow. The patch deletes from the end in blocks of up to 64 characters. The synthetic Unicode regression saves and reloads in memory. No disk fixture, daemon or network is needed by the test itself.
- The proposed whole-job limits are 1 CPU, 4 GiB RAM, 4 GiB private scratch and 900 seconds including compilation, linking and capped logs. Peaks are unknown. Use a private checkout with the tracked initial document, generation disabled and workspace paths confined to that checkout. A private Cargo target alone leaves workspace writes enabled.
- Build only the locked offline library test binary for `teamtypev` with `-j1 --no-run`. Run only `document::tests::large_replacement_survives_reload --exact --test-threads=1` with a 30-second timeout. Check that exactly 1 test passed.
- The review by `oak_tt_steer.md` covered 57 third-party build entries and 34 macro entries across platforms. It reports “No repeated disk stress identified.” 115 registry sources were unavailable. Check the actual Linux dependency set before building. Native builds can dominate CPU, linker RAM and disk writes. Require bundled libgit2 sources and disable network access for child processes too.

## Unfiltered test risk

The Linux sandbox tests for read, exists and create_dir with names ending in `swapped_for_symlink` repeatedly exchange a directory and symlink during 20,000 reads, 20,000 existence checks or 5,000 creation attempts respectively. Each may keep 2 threads busy and issue an unbounded number of renames. Avoid these tests and suites that include them.
