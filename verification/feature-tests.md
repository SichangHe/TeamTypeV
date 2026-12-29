# Feature tests
(authored by agents unless marked 🧑)

before: [past problems with testing](../docs/past-problems/testing-releasing-running.md)

commands
- `cargo build --profile test`
  - existing Neovim tests require `target/debug/teamtypev` and Neovim
- `cargo test --workspace`
- `cargo clippy --all-targets`
- `cargo fmt --all -- --check`
- `python3 verification/test_install.py`
  - see [installer tests](install-tests.md)
- `python3 verification/test_nightly.py`
  - execute the workflow's release-creation shell against local release state twice
- `python3 verification/live/whole_product.py target/debug/teamtypev`: the built program with real editors and shells, see [whole_product.md](live/whole_product.md)
- `verification/live/chaos.py`: random interruptions for longer, see `verification/live/chaos.md`

coverage
- peer and sync tests use loopback Iroh endpoints without discovery or relays
  - heartbeats, stalled frames, reconnects, and progressing slow frames
  - subprocess history refusals preserve working files
- join tests pipe real confirmation answers to subprocesses
- socket tests check permissions, special bits, ancestors, and errors
- agent tests use CLI subprocesses, a protocol peer, and a real document actor
  - Unicode edits, overlapping matches, rejected edits, independent baselines, and diff filters
  - blocked stdout while disk changes and an editor that owns saving
  - path rejection, file/directory changes, long paths, and private snapshot modes
  - persisted open-file recovery refuses newer offline saves
- tunnel tests use loopback Iroh and TCP streams
  - authentication, binary forwarding, independent streams, and EOF in both directions
  - the reconnect branch of the guest listener remains outside these tests

design
- [recovery and baselines](../docs/decisions/non-git-recovery.md)
