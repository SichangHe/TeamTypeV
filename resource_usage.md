<!-- SPDX-FileCopyrightText: 2026 TeamTypeV contributors -->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Resource usage
(authored by agents unless marked 🧑)

How much CPU, memory and disk the program and its tests take. Figures name the version or commit they were measured on; the rest is from reading the code.

## The program

Measured 2026-12-27 on 2 live shares of small text folders, version 0.9.2, Linux, limited to 2 Tokio workers and 1 Rayon worker. `teamtypev --help` quotes these figures.

- 1 process, 4 threads each; without these limits, 1 Tokio worker per CPU
- 11 h: 110 s of CPU (0.3% of a core), 34 MB peak memory, 19 MB written, 363 KB document
- 4.7 days: 55 min of CPU (0.8% of a core), 78 MB peak memory, 86 MB written, 831 KB document
- not measured: large folders, macOS

Large edits
- comparing two texts takes at most 64 MB, longer texts go in parts; 20,000 lines indented anew take 3 ms (4f8345a, 2026-12-24)
- 5,000 changes in one edit of a 200 KB file: Emacs 0.1 s, Neovim 0.2 s (4f8345a, 2026-12-24)
- deleting 13,146 characters: 0.29 s (4ecc07d5, 2026-12-22)

When the connection is bad (read in the code)
- offline editing in Neovim: memory grows with the queued edits; each retry starts 1 short local process per project
- a joiner whose sharer's address was taken by another daemon tries again at most once per second
- `teamtypev agent-edit` gives up after 30 s if the daemon does not answer; once it has sent the edit, it waits as long as the daemon takes

## Building and testing

- `crates/teamtype/build.rs` writes the completions and manuals into the workspace, also with another target directory
- development and test builds switch off the debug assertions of Hexane 0.2.1, which made large deletions 100 times slower; look at this again when updating Hexane
- `verification/live/whole_product.py`: about 40 s, up to 1 minute; 3 CPU cores on average; no internet but for the first download of the mailbox server (2026-12-29)
- `verification/live/chaos.py` with 4 people: about 4 busy cores, 75 MB per daemon, 5 MB of disk; uses public relays (4f8345a, 2026-12-24)
- `sync_liveness_tests`: 604 simulations of 2 to 4 peers in memory; `SYNC_SEEDS` raises the number
- `verification/correspondence/run_all.sh`: about 0.4 GB of memory per proof, one at a time

**Disk stress:** three sandbox tests on Linux, whose names end in `swapped_for_symlink`, exchange a directory and a link without pause during up to 20,000 reads. Leave them out on a shared computer or a disk you care about: `cargo test -p teamtypev -- --skip swapped_for_symlink`.
