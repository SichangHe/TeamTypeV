<!-- SPDX-FileCopyrightText: 2026 TeamTypeV contributors -->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Resource usage
(authored by agents unless marked 🧑)

2026-12-27 · 2 live shares of small text folders, version 0.9.2 protocol 5, Linux, 2 Tokio workers and 1 Rayon worker

- 1 process, 4 threads each; without these limits, 1 Tokio worker per CPU
- one ran 11 h: 110 s of CPU (0.3% of a core), 34 MB peak memory, 19 MB written, 363 KB document
- one ran 4.7 days: 55 min of CPU (0.8% of a core), 78 MB peak memory, 86 MB written, 831 KB document
- the figures in `teamtypev --help` come from here; not measured: large folders, macOS

2026-12-24 · hardening on 4f8345a, unoptimized build

- comparing two texts: 64 MB of table at most, longer texts in parts
    - 20,000 lines indented anew: 3 ms, before 26 s
- one waiting thread more per daemon, for watching folders anew after the system dropped events
- a joiner whose sharer's address was taken by another daemon binds a new endpoint per attempt, 1 per second at most
- 5,000 changes in one edit of a 200 KB file: Emacs 0.1 s, before 95 s; Neovim 0.2 s, before 1.5 s
- `verification/live/chaos.py`, 4 people: about 4 busy cores, 75 MB per daemon, 5 MB of disk, public relays and address server

2026-12-23 · playtest fixes on 48ff24b

- two in-memory Automerge documents and tiny text objects for the deletion regression
- headless Neovim uses a temporary file and simulated RPC with delayed replies
- no live shares or unbounded disk writes, separate clearance for Rust builds

2026-12-23 · cursor removal on 2d8edeb

- one existing document actor fixture and one in-memory postcard round trip
- no network or live shares, no polling, compilation requires a separate resource check

2026-12-23 · Neovim 0.13 review on bd7251d

- cursor conversion scans at most one line per endpoint
- headless check uses a single in-memory line without a daemon or file writes

2026-12-23 · Nightly staging review on 0f85b76

- same 3 GitHub-hosted release builds and plugin packaging as normal
- staging skips publication and keeps one copy in a draft
- local review streams one archive at a time without compiling
- ARM installer check uses one GitHub ARM Linux runner for up to 5 minutes
    - one binary download, digest check, unpack and version check in a temporary home

2026-12-23 · static review of agent edit confirmation on a7364ba

- one Tokio watch channel per edit holds only the latest delivery state
    - no new tasks, disk writes or network requests
- before submission, stop after 30 s without a daemon reply
- once submission starts, warn at the deadline and keep waiting on the same socket
    - dropping the connection cannot cancel a queued edit
    - no retries or polling loop
    - a stalled daemon can leave the CLI waiting indefinitely
    - distinguish lost acknowledgement from confirmed rejection and failed close
- `agent_edit_deadline_preserves_submitted_request`
    - two in-memory channels and short timers, no daemon or filesystem
    - compiling the CLI test still requires a reviewed build

2026-12-22 · large replacement on 4ecc07d5, same document source and lock as ef3e5f3

- one isolated Linux regression per build, 1 CPU, 4 GiB shared RAM and scratch, no swap
    - 900 s total, including 120 s for the exact test
    - sampled maximum 2.52 GiB across the two splice timing runs
- deleting 13,146 characters took 40.57 s with default test assertions
    - 0.29 s with Hexane debug assertions disabled
    - Automerge optimization level 2, TeamTypeV level 0 in both
    - history and reload passed in both
- dev and test builds skip Hexane 0.2.1 debug assertions
    - avoids repeated full column scans during deletion
    - retains overflow checks and other crates' assertions
    - revisit when updating Hexane

2026-12-21 · eae4573 plus the Neovim reconnect changes

- headless Lua protocol tests
    - 1 Neovim process, no daemon or build
    - small in-memory buffers, simulated transport
    - 5 s timeout, 512 MiB address space limit, swap and ShaDa disabled
- offline editing
    - memory grows with disconnect snapshots and queued edits
    - lost replies can retain an extra buffer
    - each retry starts a local client process per disconnected project

2026-12-18 and 2026-12-19 · static reviews on 76cad6a and 4ecc07d5

Static check 2026-12-18 at `76cad6ab403f89c9bf19944063ffb972807d41b8` with 15 local lines removed from `crates/teamtype/src/sync_liveness_tests.rs` after queue drain. Whole-job CPU, RAM and I/O peaks unknown.

## Distributed verification

- The `teamtypev` library filter `sync_liveness_tests` exercises 2–4 in-memory peers in 604 default simulations. Document histories, serialization and queues use memory. Increasing `SYNC_SEEDS` increases CPU work. Debug output can grow logs. No repeated disk writes found in these test bodies.
- Cargo builds before filtering. Build jobs and test threads have separate limits. The earlier attempt at `f7a704a` failed at the user bus before any confirmed build. Its 2 cores and 5 GB were requests. The old selector `teamtype` differs from the package name `teamtypev`.
- Even with a target override, `crates/teamtype/build.rs` recreates workspace completions and manuals. Concurrent or repeated clean builds can cause substantial writes. See the partial dependency review below.
- The serial Verus recipe in `verification/correspondence/run_all.sh` mentions about 0.4 GB RSS per invocation. Solver coverage and measurement provenance are unknown. The 4 GB guard is not a memory limit.

## Large replacement regression

Static review on 2026-12-19 of `4ecc07d5` plus the proposed document patch (SHA-256 `314adda0562301cb824cd68bea45bb519d1e096e6322dfdeffaabb7b8ab87874`). Excludes the local sync test edit. No build or Exxact run authorized.

- Repeated searches over deleted characters in Automerge 0.10.0 may drive CPU time up as deletions grow. The patch deletes from the end in blocks of up to 64 characters. The synthetic Unicode regression saves and reloads in memory. No disk fixture, daemon or network is needed by the test itself.
- The proposed whole-job limits are 1 CPU, 4 GiB RAM, 4 GiB private scratch and 900 seconds including compilation, linking and capped logs. Peaks are unknown. Use a private checkout with the tracked initial document, generation disabled and workspace paths confined to that checkout. A private Cargo target alone leaves workspace writes enabled.
- Build only the locked offline library test binary for `teamtypev` with `-j1 --no-run`. Run only `document::tests::large_replacement_survives_reload --exact --test-threads=1` with a 30-second timeout. Check that exactly 1 test passed.
- The review by `oak_tt_steer.md` covered 57 third-party build entries and 34 macro entries across platforms. It reports “No repeated disk stress identified.” 115 registry sources were unavailable. Check the actual Linux dependency set before building. Native builds can dominate CPU, linker RAM and disk writes. Require bundled libgit2 sources and disable network access for child processes too.

## Unfiltered test risk

The Linux sandbox tests for read, exists and create_dir with names ending in `swapped_for_symlink` repeatedly exchange a directory and symlink during 20,000 reads, 20,000 existence checks or 5,000 creation attempts respectively. Each may keep 2 threads busy and issue an unbounded number of renames. Avoid these tests and suites that include them.
