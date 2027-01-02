<!--
SPDX-FileCopyrightText: 2026 TeamTypeV contributors

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Robustness plan
(authored by agents unless marked 🧑)

goal: whole kinds of bugs become impossible by design, instead of being fixed one at a time

evidence: the 190 bug fixes up to Dec 29, 2026, by root cause
- which text of a file is true, and from which base to merge: 51 fixes, 45 lost, doubled or garbled text
- each editor plugin does the session on its own: 57 fixes, 34 of them text
- 109 fixes changed lines of an earlier fix
- connections became one pure state machine (`peer/links.rs`): only 2 connection fixes since

4 rules
- 1 durable store: a decision takes effect only after it is saved
  - effect: an answer to an editor, a message to a peer, a write of a file
- 1 base per file: all text up to it is in the saved document
  - any other content on disk is an outside change from that base, never from a guess
- every edit has a name: session and number
  - saved together with the edit, so an edit sent again is applied once
- 1 ordered queue per receiver, filled by the document actor, which never waits for a receiver

steps, each a working product
- 1 queues
  - done: `outbox.rs`: text, cursors and answers to one receiver in one order
    - a receiver asks when it can send: the editor's writer task, the peer's `SyncActor`; cursors of one person merge until then
    - text for a peer follows from the document; a cursor goes once every change is acknowledged or sent
  - an editor with more than about 64 MB unread is disconnected, and stops nobody else
    - it still gets all that was queued, then the end of the stream; a `client --session` then opens again as after a lost daemon
  - an orderly stop takes no more edits and first writes every answer, for at most 2 s
  - every message ends with a save; if it fails, nothing that follows from the document goes to an editor, a peer or a file until a retry works
    - retries: every 5 s, and when a user saves
    - at once go only `daemonWriter`, a refused `open`, a save refused because saving fails
      - not a refused `edit`: the editor would open the file from its last confirmed text and repeat earlier edits whose answers still wait
- 2 whole-product checks
  - `exec.rs`: the only place that starts a program; Clippy refuses others
  - the built program, real shells and editors, every documented command, under a process limit
  - faults: kill, full disk, stopped editor, delayed and reordered delivery
  - built: `exec.rs` and [the whole product](../verification/live/whole_product.md), without delayed delivery
- 3 store
  - built and in `main`: [rules, store, conversion, simulation](file-store.md)
  - SQLite in `.teamtypev/`, for the document's changes, bases, open writes, applied edits
    - chosen over an own journal: torn and half-finished writes are its solved problem; ours had them (`f4f6100a`)
    - cost: a C library in the build, 1.8 MB (21.5 to 23.3 MB)
  - a file is `Clean(base)` or `Intent(base, new, staged file)`; a pure core decides, as in `peer/links.rs`
  - after a kill the staged file tells whether the exchange happened
  - replaces `doc`, `pending-writes`, `displaced-*`, `.base`, `removed-*`, `open-files`, the base entries in the shared document, `was_written`
  - an older program must refuse the new store, not start empty beside it
- 4 one editor session for all editors
  - done but for the release of the Obsidian plugin
  - in `main`: [the session, and `teamtypev save` for a missing daemon](editor-session.md); Emacs, Neovim and VS Code use it. Obsidian keeps its own session and uses `teamtypev save`; that is in the plugin's `main`, not released, and waits for a Nightly with `save`
  - `teamtypev client` keeps the tab's text, unanswered edits and reconnecting; for the other editors it only passes bytes on
  - a plugin reports changes, applies a patch only when it has reported nothing newer, and sends its full text when unsure
  - without a daemon, a plugin must not guess what the file already holds: it gives its named edits to a command that opens the store under the daemon's lock, applies them, writes the file and ends
    - needs the store of step 3; the edits' numbers tell which are applied already, and a starting daemon waits for the lock
    - takes the text on standard input, with its length, and changes nothing if it is cut off; ends by itself if the editor is gone
      - measured as Obsidian quits, on Linux: a synchronous start passed on all 300 KB in 11 ms, a detached one only 146 KB; macOS not tested
    - else 2 guesses stay (Obsidian saves the note itself): which unanswered edits an ended daemon had written, and whether a starting one merged the same text
  - stays in plugins: undo, write guards, buffer lifecycle
  - order: Emacs, Neovim, VS Code; each move deletes the plugin's own copy
  - `agent-edit` does not move onto the session: it is one short edit with no buffer, and the session has no idea of the same command run again; using it in-process needs a new driver bigger than what is below. It uses what the session rests on, in `agent_edit.rs`:
    - its edit is named (session, `n` = 1); after a lost connection it asks `applied`, whose answer is final, or without a daemon reads it from the store. So it says that an edit is in or not; only if neither answers within 10 s, that it is not known
    - from before the edit is sent until its caller is told, a record under `.teamtypev/agent-edits/` names the session, under a hash of (agent, file, old, new), locked while the run lives. The same command run again within 1 h takes an unlocked record: the edit is in, and the text still shows it (holds `new`, and `old` only if `new` does) → it says so and applies nothing; made but changed or undone since → it says so, fails and drops the record, so that the next run applies it; never made → it applies anew; the daemon hangs → it says that this is not known and keeps the record; a session that is forgotten (10,000 newer ones, 30 days, a fresh store) → it says that this is not known, and applies nothing. Of 2 reruns at once, the one that finds the record locked is a new request
    - while the daemon hangs, it waits
    - an older daemon, which cannot name edits, is refused before anything is sent
- 5 a cursor names the text version it stands in; needs a new peer protocol, so with the next forced one
- 6 delete code and proofs that nothing needs any more; looked through on Jan 2, 2027, and little is left
  - the editor protocol stays: `client --session`, `agent-edit`, `teamtypev save` and Obsidian speak it. Only the field `savesFile` can go
  - the conversion of old folders (`start.rs`) stays while folders from before the store exist; no Nightly has the store yet
  - `verification/positions` proves an earlier, Ropey-based version of what `position_core.rs` now does, which `verification/inplace` proves as shipped. Deleting a proof needs the human's yes
  - `concurrency`, `protocol`, `replace_proof` are partly superseded by the proof of `ot_core.rs`; what they alone still show is not known

unexplained: once in 56 runs of the whole-product part `chaos` a line deleted in Neovim returned; replaying a kill between saving and answering did not show it
  - 1 way to it, found by the simulation of step 4: the daemon compared a file that changed while it was down by characters, deleting and typing again a line that stayed, which brought back what a peer deleted in it; not shown to be what `chaos` met

not rewritten: Automerge, Iroh, `peer/links.rs`, `ot.rs`, `ot_core.rs`, `sandbox.rs`, `types.rs`, Git forwarding, undo in the plugins

proofs
- keep those of the shipped code in `verification/inplace`
- built: recovery from any saved state gives `Clean` with the right base

still possible afterwards
- with an editor that does not name its edits (the plugins before step 4): an edit that the document has and whose answer never reached the editor is there twice, once the editor reconnects
  - also: a line break deleted so and typed again is lost; a line the daemon tells as deleted and new can bring back what was deleted in it
  - the daemon is killed after saving it and before sending the answer: about 1 ms (measured), or as long as the editor does not read; at an orderly stop only if it does not read for 2 s
    - with Obsidian on a busy computer, and a new word every few ms: in 26 of 104 kills
  - not if the editor names its edits (`named_edits.rs`): the store has their numbers. Obsidian does, and Emacs, Neovim and VS Code through [`client --session`](editor-session.md)
  - an editor that writes the file itself while no daemon runs does so without those numbers: `teamtypev save` takes them; the released Obsidian plugin does not use it yet
  - the editor is reloaded, or loses its connection, while saving fails
- an editor that never reports a change
- a program that writes a whole file from an old copy
- a merge that keeps everything and still reads badly

against this plan
- the present code may be past its worst, and steps 3 and 4 replace the parts where a mistake loses text
  - so 1 and 2 come first, and the checks of 2 must pass on old and new code alike
- rejected: disk and tabs as Automerge replicas, without operational transform
  - it throws away the best-proved part; speed on long files unknown
