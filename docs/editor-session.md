<!--
SPDX-FileCopyrightText: 2026 TeamTypeV contributors

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# One editor session
(authored by agents unless marked 🧑)

Step 4 of the [robustness plan](robustness.md): `teamtypev client --session` keeps what each plugin kept itself.

- `editor_session.rs`: every decision, pure (event in, actions out), as `peer/links.rs`
- `editor_session_shell.rs`: stdin, socket, journal files, timers
- `editor_session_sim_tests.rs`: seeded deaths and delays around the real core and the daemon's OT and named edits
- the peer protocol does not change: to the daemon, the client is an editor that names its edits
- the daemon also saves a version for `applied` (below), and for the `open` of a named session and a file changed while it was down it compares texts word by word (`kept_diff`), so that a line that stays is not deleted and typed again, which would bring back what a peer deleted meanwhile

## The plugin's part
4 values per shared buffer
- `tab`: a random name per open
- `turn`: how many changes it has reported
- `seen`: how many patches it has applied
- whether the buffer changed since the last report

3 rules
- until the client says `kept`, report nothing and keep the text of the `open`; a client that ends before that gets a fresh `open` with it
- report each change as the full text; so it cannot be wrong about what changed
- apply a patch iff its `turn` is yours and nothing is unreported, then say `applied`; else report what is unreported, and drop it
  - a patch that fails to apply: report the text, also if unchanged; the patch comes again
- client gone: start a new one and `open` each buffer with `resume`, its `turn`, `seen` and present text; ignore all that still comes from the old one

it keeps undo, write guards and the buffer's life

## Messages
JSON-RPC with `Content-Length`, as before. Notifications, except `hello` and `save`.

| plugin to client | |
|---|---|
| `hello {pid}` | first; the answer is an error if the daemon cannot name edits |
| `open {tab, uri, text, resume?: {turn, seen}}` | |
| `change {tab, text, point?}` | the whole shared text; `point` (cursor) tells where among equal characters the change was |
| `applied {tab, seen}` | after each patch that was applied |
| `save {tab}`, `cursor {tab, ranges}`, `close {tab}` | |

| client to plugin | |
|---|---|
| `kept {tab}` | the text of the `open` is in the journal: report from now on |
| `opened {tab}` | the daemon shares it |
| `patch {tab, turn, delta}` | |
| `stopped {tab, why}` | no longer shared: keep the text, refuse to write it, tell the user |
| `connected {up}` | for the user; typing goes on without a daemon |
| `cursor {…}` | as from the daemon |

versions
- old plugin, new client: without `--session` it passes bytes on, as before
- new plugin, old client: it refuses `--session`; the plugin says to update TeamTypeV
- new client, old daemon: `hello` answers that the daemon needs an update

## Which version the text is
A text alone does not tell which of equal characters is meant, so `open` names the version of the document that its text came from.
- the daemon saves per session, in the transaction that saves `n`: the `heads` that the editor's text had after edit `n`, and the edits it has sent the editor since (`ahead`, at most 64 KiB; else no version). Removed with the session
- `applied` answers `{n, version: {heads, ahead}}`; the client drops the edits of `ahead` that `base` already has, journals the rest, and names it in the next `open`
- the daemon sends what was typed since that version; without it, or if the text there differs (another share, a folder made anew), it compares the texts
- store layout 4; the unreleased layouts before are refused
- old plugins see only an extra field in the answer to `applied` (Obsidian 0.2.3 reads `n` only)

## Who numbers edits
The client: a new session name for each `open` it sends the daemon, edits 1, 2, …
1 change of the plugin is 1 edit for each separate place that it changed (at most 32), and at least 1: an empty one makes the daemon send again what that change crossed.

## What the client keeps
per tab
- `base`: the editor's text as of the last edit that the daemon has answered
- `log`: what happened in the editor after `base`, in order: typed changes and applied patches
- patches sent to the plugin and not yet applied or crossed
- `session`, `turn`, `seen`
- a journal file `.teamtypev/tabs/<tab>`, appended **before** anything it describes leaves the client
  - not synced to disk: it has to outlive the process, not the computer
  - a torn last record is dropped: nothing that depends on it has left
  - rewritten as 1 record once it has grown past the text

What an editor that is gone left is sent by a core and a daemon connection of its own: the daemon transforms 1 file of 1 connection, and the client's editor may have the same file open.

## The fact it rests on
A patch is passed on only if the daemon made it after all edits sent, and the daemon sends only what it has saved.
So a patch that the editor applied before change `n+1` was made by a daemon that had saved at most `n`, and after a change that the daemon has not saved, the editor got no patch.
So with `applied = n`: the text before change `n+1` is right to open with, and the changes after it apply to it as they are.
The daemon's answer to that `open` crosses them and comes again, transformed, as after any typing.

## Deaths
| what dies | what happens |
|---|---|
| daemon | the client keeps taking changes; once every patch sent is applied or crossed, and the daemon is back: `applied(session)` = `n`, fold `log` up to change `n+1` into `base`, `open` `base` under a new session, send the rest |
| client | the plugin resumes. The journal gives the editor's text as of the last change that was recorded; `seen` tells which recorded patches it applied after that; the difference to the plugin's text is exactly what was typed and lost; it is 1 change. Then as after a daemon's death |
| both | the same; the new client waits for the daemon |
| editor | the client sends what it has, waits 2 s for the answers, closes. Without a daemon it keeps the journal and ends; a later client of the folder, seeing that `pid` is gone, sends the rest |
| editor and client | what the client had not read is lost with the editor; what it recorded is sent later |

- no journal although `turn` or `seen` is not 0, or counts that the journal cannot explain: `stopped`, never a guess
- `applied` = `null`: nothing of the session arrived, or the daemon forgot it (30 days, or 10 000 sessions): from `base`; a left journal that old goes to `.teamtypev/trash` as a text file instead

## Other cases
- refused edit: ask `applied`, fold, `open` again, send the difference from `base` to the editor's text as 1 change; refused again: `stopped`
- refused `open`: Git runs: again in 1 s; else `stopped`
- file changed on disk, or peers edited, while disconnected: it is in the daemon's document; the `open` brings it as a patch
- file deleted while disconnected: `stopped`, not created again
- undo: the plugin's; its result is a change like any other
- 2 editors on 1 file: 2 clients, 2 tabs; the daemon transforms between them, as before
- `close` without a daemon: the client keeps the tab until its changes are answered; a new tab of the same file waits for it
- `save` without a daemon: an error

## Attacks on the design
| counterexample | answer |
|---|---|
| client dies with changes the daemon has not seen, after patches that the editor may or may not have applied | patches are recorded before they are sent, and `seen` says how many of them came before the lost changes |
| the plugin reports while a patch is on its way | `turn` differs, both sides drop it, the daemon sends it again |
| the plugin changes nothing but drops a patch | an empty edit, so the daemon sends it again |
| the daemon dies while a patch is on its way to the editor | the client opens only once it knows whether it was applied |
| the client dies between `applied` and the new `open` | the fold and the new name are recorded before `open`; the daemon answers `null` for it: from `base` |
| the client dies, the old one's patch is still unread in the editor | the plugin ignores the old connection; the patch counts as not applied |
| another editor's client takes a journal that is about to be resumed | only journals of a `pid` that is gone, and each is locked |
| the daemon's `open` patch arrives while typed changes are unsent | they are sent with the `open`, so the patch is crossed |

found by the simulation, not by reading
| found | answer |
|---|---|
| the plugin types and the client ends before the client has journaled the `open` | `kept` |
| a left journal waits behind the client's own tab of the same file, for ever | its own connection |
| after a reconnect, deleted words return: the daemon's `open` compared lines | `kept_diff` |
| several places in 1 report, sent as 1 change, delete and retype what lies between | 1 edit per place |

## What the simulation shows
2 editors, 1 peer and a program, 500 random steps with kills of each part, 20 000 seeds
- never: lost text, unequal texts, a buffer given up, a word there twice
- 1 seed: a deleted word is back. The editor opened what it read from a file that was behind (here the daemon was down), so there is no version, and the texts do not tell what happened: file `与丒专⏎丣⏎`; another deletes `与` and the line break after `专`, the editor deletes line 1; `丣⏎` is meant, `丒专丣⏎` is the result, as the comparison cannot tell that from line 1 removed and `丒专` typed before `丣`
- 165 seeds (0.8%): a word torn that stays whole if the same actions, each on what its author saw then, are replayed in Automerge alone, with either side arriving first. A torn word that is torn there too is not counted
  - cause: the editor protocol places by position, with no anchor. `ab⏎`: others add `z ` after the line break and then delete the break, while the editor types `c` at the start of line 2; result `abz c`, Automerge `abcz `
  - closing it needs anchors in the editor protocol, or the client working on the Automerge document
- without any death and without a peer: nothing, 3 000 seeds; without a daemon death: 31 torn, 1 back, of the same kind (no version)
- the test (300 seeds and 3 more) names the 3 known torn seeds; any other failure fails it
- it fails on each broken rule tried: unnumbered edits, no version in `open` or in `applied`, `seen` ignored, any patch passed on, no empty edit, journal after sending, `open` with the editor's text, 1 change per report, no `kept_diff`, a patch over an unreported change; a unit test fails without the wait for patches

## Limits
- typing without a pause delays others' changes, as before
- each report is the whole text: time and memory per key grow with the file; Emacs takes 13 ms to make and send 1 of 1 MB
- a daemon that forgot a session while it had an unanswered edit: that edit may be there twice
- an editor that stops reading grows the client's memory
- without a daemon nothing is written to the files; a command that does that is not built
