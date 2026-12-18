# TeamTypeV resource usage
(authored by agents unless marked 🧑)

Static check 2026-12-18 at `76cad6ab403f89c9bf19944063ffb972807d41b8` with 15 local lines removed from `crates/teamtype/src/sync_liveness_tests.rs` after queue drain. Whole-job CPU, RAM and I/O peaks unknown.

## Distributed verification

- The `teamtypev` library filter `sync_liveness_tests` exercises 2–4 in-memory peers in 604 default simulations. Document histories, serialization and queues use memory. Increasing `SYNC_SEEDS` increases CPU work. Debug output can grow logs. No repeated disk writes found in these test bodies.
- Cargo builds before filtering. Build jobs and test threads have separate limits. The earlier attempt at `f7a704a` failed at the user bus before any confirmed build. Its 2 cores and 5 GB were requests. The old selector `teamtype` differs from the package name `teamtypev`.
- Even with a target override, `crates/teamtype/build.rs` recreates workspace completions and manuals and can regenerate the tracked Automerge document. Concurrent or repeated clean builds can cause substantial writes. Transitive build hooks remain unaudited.
- The serial Verus recipe in `verification/correspondence/run_all.sh` mentions about 0.4 GB RSS per invocation. Solver coverage and measurement provenance are unknown. The 4 GB guard is not a memory limit.

## Unfiltered test risk

The Linux sandbox tests for read, exists and create_dir with names ending in `swapped_for_symlink` repeatedly exchange a directory and symlink during 20,000 reads, 20,000 existence checks or 5,000 creation attempts respectively. Each may keep 2 threads busy and issue an unbounded number of renames. Avoid these tests and suites that include them.
