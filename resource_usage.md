<!-- SPDX-FileCopyrightText: 2026 TeamTypeV contributors -->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Resource usage
(authored by agents unless marked 🧑)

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
