# Past problems: changing the daemon, the protocols and the proofs
(authored by agents unless marked 🧑)

read before you change `crates/` or `verification/`; each: what one saw, why, what to do
- also: [the 4 rules](../robustness.md) of the redesign

protocols
- old and new builds dropped each other and reconnected several times a second
    - the wire format changed, the protocol ID did not
    - any incompatible change: raise `ALPN` in `wire.rs`, and add the old one to the test `forwarding_protocol_rejects_legacy_alpn`
        - that test only forbids old values; nothing notices a format change (`dd80e406`)
    - everyone in a session must then update together
- a daemon change broke an editor, with all checks green
    - the editor protocol has 4 clients: Neovim, VS Code, Emacs, and Obsidian in its own repository; plus `agent-edit`
    - the plugin workflows run only when their own folder changes; the whole-product check runs a small part of the VS Code tests and nothing of Obsidian
    - change all clients and `book/src/editor-plugin-dev-guide.md` together; run [the plugin tests](changing-a-plugin.md) by hand
    - a client too old for the daemon must get a clear refusal, as `daemonWrites` does (`e552ddc6`)

crash and restart
- text doubled, or old text back, only after a kill at some moment
    - a repeated cause: the order of saving, writing, sending and clearing a record was off by one step
    - a new state file or step: add the kill point to the simulation (`daemon_race_tests.rs`, "the daemon killed at every point of a removal"), also a second kill right after the restart (`f50a834c`, `a73e1fa7`, `b88b6ea3`)

files changed by other programs
- a change arrived only once some other file changed
    - the watcher ignored a kind of event; any other event is followed by a look at all files, which hides that
    - test each change alone, with quiet before and after: `verification/live/moves.py`

memory
- a test of big pastes ran out of memory on GitHub, though it passed locally
    - not the paste but its deletion: Automerge 0.10 takes about 5 µs per deleted character on each side, and about 600 bytes where the change arrives; pasting 1.6 MB takes 15 MB
    - Automerge 0.13 is about as slow and large; smaller changes help only if applied one by one, which is slower
    - keep deletions in tests small, and measure the peak before you blame a change

lints and toolchains
- CI turned red without a code change
    - workflows install `stable` Rust; each new release brings new Clippy lints
    - fix the lint; then review the proof goldens that the edit moved (`corr.py update`) (`c3ce6770`, `5fb9ac20`)
- local Clippy passed, GitHub's failed
    - GitHub runs `clippy --all-targets --all-features`, also on macOS, and `README.md` is crate documentation, so product names there count
    - run the same command; add names to `doc-valid-idents` in `clippy.toml` (`5ea744dc`)
- the build for browsers broke, though everything local passed
    - nothing local builds it unless asked
    - `cargo build --locked -p teamtypev --lib --no-default-features --target wasm32-unknown-unknown` (`d968d5ba`)

proofs
- a passing proof was taken to say more than it does
    - "both sides end alike" also holds for a merge that deletes everything
    - state what must be kept, and try a wrong version (mutant) that the proof must refuse (`eb645630`)
- 7 proofs were invalid for weeks, though they passed
    - each assumed a property that the real library lacks: it holds only for edits that fit the text
    - prove or test each assumption against the real crate before building on it (`422f7189`)
- "the daemon is proved" was read into proofs of copies and parts
    - unmarked code is not checked, and a daemon that drops edits around the merge passes
    - report which lines are proved, which are copies, which are only tested
- the checker accepted hidden steps: endless loops marked as allowed, code only Cargo compiles
    - `corr.py` refuses a list of words; it cannot find a new trick
    - read every new golden diff and every `assume`-like line (`9f2699d9`)
