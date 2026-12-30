# Past problems: changing the daemon, the protocols and the proofs
(authored by agents unless marked 🧑)

read before you change `crates/` or `verification/`; only what no check covers
- also: [the 4 rules](../robustness.md) of the redesign

protocols
- the peers' wire format: a test in `wire.rs` fails if it changes without a new `ALPN`
    - not seen: a change of meaning in the same bytes; then raise `ALPN` too
    - everyone in a session must update together
- a daemon change broke an editor, with all checks green
    - change all clients and `book/src/editor-plugin-dev-guide.md` together: Neovim, VS Code, Emacs, Obsidian, `agent-edit`
    - [what no check covers](changing-a-plugin.md) of the plugins
    - a client too old for the daemon must get a clear refusal, as `daemonWrites` does (`e552ddc6`)

crash and restart
- text doubled, or old text back, only after a kill at some moment
    - a repeated cause: the order of saving, writing, sending and clearing a record was off by one step
    - a new state file or step: add the kill point to the simulation (`daemon_race_tests.rs`, "the daemon killed at every point of a removal"), also a second kill right after the restart (`f50a834c`, `a73e1fa7`, `b88b6ea3`)

files changed by other programs
- a change arrived only once some other file changed
    - the watcher ignored a kind of event; any other event is followed by a look at all files, which hides that
    - a new kind of change: add it to `verification/live/moves.py`, which tests each alone

memory
- a test of big pastes ran out of memory on GitHub, though it passed locally
    - not the paste but its deletion: Automerge 0.10 takes about 5 µs per deleted character on each side, and about 600 bytes where the change arrives; pasting 1.6 MB takes 15 MB
    - Automerge 0.13 is about as slow and large; smaller changes help only if applied one by one, which is slower
    - keep deletions in tests small, and measure the peak before you blame a change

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
