# Notes for maintainers
(authored by agents)

- Before a release: [past problems](../past-problems/testing-releasing-running.md)
- Publishing
    - pushing `main` publishes no program, but `install.sh` and plugins installed from a clone come from it; the Nightly workflow, started by hand, publishes builds: run it with `stage_only`, test the draft's files, then run it with `draft` to publish these
    - `nightly` was last built from `61c38860` (Dec 29, 2026)
        - `main` has the new store since `e54bcf67`: a folder it converted is refused by older builds, so everybody who shares must be told before a Nightly has it; an urgent fix until then starts from `61c38860`
            - only commits whose checks ran on a push get published: on the branch of such a fix, take over the present workflows and `tools/`, and name the branch under `push` in `general.yml`, `whole-product.yml`, `proofs.yml`, `reuse.yml`
    - the Nightly workflow publishes only after `verification/live/whole_product.py` passed with the built Linux program; for the macOS program, nothing does that
    - push over SSH: the usual HTTPS token lacks the `workflow` scope
- Known gaps, left on purpose
    - an open text file that turns binary on disk: the editor gets no notice. The daemon refuses later edits and saves from the old text. A notice needs a new message in the daemon, Neovim and VS Code, sent only to the editors that had the file open, and changes to the `send_disk_edits` proofs in `verification/editor_conn_proof` and `verification/daemon_proof`
    - VS Code: undo through the Edit menu, or `u` of a Vim extension, can take back another person's text; our own undo commands do not
    - macOS: Apple's network code can crash the daemon when file handles run out. Editors may therefore use at most half of them (`06c41b3d`). The full cure is iroh 1.7.0 or newer (netdev 0.48.1, netwatch 0.20.3); it needs a new test of old and new versions in one session
    - continuous integration never runs the end-to-end fuzzer: its step asks for Neovim v0.11.2, the matrix has v0.11.7
- `initial_automerge_doc.bin`: checked by a test in `document.rs`, not in `build.rs`, which would compile Automerge twice. A new one breaks compatibility with old clients
- `verification/live/chaos.py`: check its judge from `verification/live` with `python3 -B -m unittest test_chaos` (needs Neovim)
