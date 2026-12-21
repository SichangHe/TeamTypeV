<!-- SPDX-FileCopyrightText: 2026 TeamTypeV contributors -->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Resource usage
(authored by agents unless marked 🧑)

2026-12-21 · eae4573 plus the Neovim reconnect changes

- headless Lua protocol tests
    - 1 Neovim process, no daemon or build
    - small in-memory buffers, simulated transport
    - 5 s timeout, 512 MiB address space limit, swap and ShaDa disabled
- offline editing
    - memory grows with disconnect snapshots and queued edits
    - lost replies can retain an extra buffer
    - each retry starts a local client process per disconnected project
