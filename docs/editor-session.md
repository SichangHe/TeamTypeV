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
- the peer protocol does not change (to the daemon, the client is an editor that names its edits); the daemon also saves a version for `applied` (below), and for the `open` of a named session and a file changed while it was down it compares texts word by word (`kept_diff`), so that a line that stays is not deleted and typed again, which would bring back what a peer deleted meanwhile

## The plugin's part
4 values per shared buffer: `tab` (a random name per open), `turn` (changes reported), `seen` (patches applied), whether the buffer changed since the last report

3 rules
- a buffer is shared only from `opened` on: until then, and for a file that is ignored or refused, the editor treats it as its own, and no journal holds its text
- report each change as the changed region `{from, n, text, length}` in characters, `length` of the whole text after it, or as the whole text when unsure; a region that does not fit is answered with `resend`
- apply a patch iff its `turn` is yours and nothing is unreported, then say `applied`; else report what is unreported, and drop it
- the text of a patch that is not yet answered is never reported as the user's own: the client has no `applied` for it, so it would count as typed and stand twice. An editor that quits, or leaves the apply by an error, between the two reports nothing of the buffer, or says `applied` first
- a patch may wait, in its order, while a command of the user is under way that another's line would upset: it counts as not applied until then. A report or a new client drops those that wait, and they come again
  - a patch that fails to apply: report the text, also if unchanged; the patch comes again
- client gone: start a new one and `open` each buffer with `resume`, its `turn`, `seen` and present text; ignore all that still comes from the old one

it keeps undo and the buffer's life; it never stops the user from saving

## Who writes a shared file
Only the session: the daemon, or without one the client. A file that the editor wrote beside them held text that they then got as an edit too, so twice.
- the editor waits 16 s for `save` (Emacs 15 s); a daemon that goes away or comes meanwhile is the client's business
- no answer: the editor asks the client for something that it refuses at once
  - the client answers: the daemon hangs. The save fails, the buffer stays modified, the text is in the journal. The next saves wait 1 s, so that saving all waits once
  - it does not: the editor kills it, starts one that resumes, and asks once more
- a save that fails for any other reason (no usable saved data, say) is told the same way
- the user's way out, Neovim's `:w!`, or yes to Emacs's question: `close` with `drop`, then the editor writes, then shares the buffer anew
- a change that no hook told of (seen before the next one by the tick): report the whole text

## An editor that brings texts back
VS Code, after a reload, a crash or a quit, shows an unsaved file again as it backed it up. It writes a backup 1 s after the last change, so none while somebody keeps typing: a backup is any age.
- such a plugin reports changes also before `opened`, so that what it brings back is in a journal; a daemon that never had the file gets them after `open`
- it always says `resuming`; its tabs' journals stay until it closes the tab, also after it has ended and all is sent; without anything to send, 29 days. A `close {drop}` of a tab that the client does not hold says that nothing brings its text back: its journal is forgotten at once if all of it was sent, else it is sent now, as what an ended editor left (VS Code may not have backed up the last keys before it was killed)
- it keeps each tab's name by file, as soon as the client has read its `open`; a new tab with the brought text is `open {tab: new, restored: old}`
- the client first sends what the old journal has that the document lacks; the new tab waits behind it, then starts from the brought text, and gets the rest as patches. Nothing of the brought text is sent as typed: nothing doubles, and nothing that others deleted comes back by it
- no copy only for the latest text, or an earlier one of which nothing was removed since (its characters are all still there, in order); else, so also for a text that the tab never had (a journal remembers 10 000, at most about 200 KiB), or without its journal (another running client holds it, or what was left went to the trash): a copy goes to `.teamtypev/trash` (`copied`), and the tab shows the shared text
- a brought text equal to the client's latest: the new tab goes on with the old journal under its name; nothing to merge, nothing to wait for. The journal is renamed, so that it is the only one with that text, also after a kill. A client that was killed right after the rename left it under the new name: the next one takes it from there
- equal texts, as after typing and removing: which one is meant does not matter, as none is sent. But the backup may be newer than the client's latest, with what was removed typed again and never heard of: so the copy for an earlier text that has what the latest lacks
- not guessed: typing that the backup has and the client never heard of is only in the copy. It cannot be told from others' text that the client does not know the tab to have
- its clients send what ended editors left only after `hello`, and not the tabs that they resume

VS Code's plugin
- after VS Code itself was killed, a document that it brought back is not said to be unsaved at first: a text that differs from the disk counts as brought back
- `resuming` names every kept tab of the folder: after it was killed, VS Code shows some only later. A tab that 2 activations in a row do not show is kept no longer, and a later client sends what it left
- a tab shared anew without a brought text has its old journal forgotten
- "Don't Save" has VS Code read the file again. With a daemon it gets the tab's own text: nothing is taken back. Without one it gets the disk's: the plugin closes the tab with `discard` and shares it anew. A reload, a quit that keeps backups and a change of language mode read nothing, and discard nothing
- a rename by VS Code, per shared tab of a renamed file or folder, all at once: hold others' patches (`freeze`), save, close the tab, and open the new name directly as `teamtypev:`, as VS Code opens a new document before it says that the rename happened. The plain `file:` tabs that VS Code itself opens for the files of a renamed folder are not shared, and the clean ones are closed. The tab leaves the session only once it is closed. It stays open, shared, with a warning that says what becomes of the old file, if it is not saved (refused, daemon hung, closing cancelled), or was saved only after VS Code, which waits `files.participants.timeout`, had renamed. That warning waits until the rename is done, to name what the new file has
- VS Code says nothing of a rename that fails, and there is no bound on how long the others it asks may take. So 5 s after the plugin is done, a closed tab of a file that is still there is opened and shared again. If VS Code then says that it renamed after all, that tab is closed as above, and the mark on the new path, which keeps its plain `file:` tab from being shared, holds only once the old file is gone
- an old file that is there again after the rename, as by "Save" in the dialog of the closing answered late, is said so
- a revert without a daemon throws the client's record away (`close {drop}`): the reverted text may hold what another program wrote, which the daemon would else get a second time
- a new tab appears once it is `opened`, waiting at most 3 s, so that nothing is typed into a text that the daemon does not have
- a file that was never `opened`, as without a daemon, it writes itself at a save, if the disk still has what the tab started from
- an ending client gets 300 ms: the next window's client cannot take a journal that the old one holds. The client waits no longer either for a daemon's answers, as after the extension host was killed

copies that the plugin cannot avoid, each said in a message that names the file
- the extension host dies and its window lives: keys typed until it is back are in no journal, and go to a copy. The plugin cannot prove that its document never closed (one that VS Code brought back and was typed into before the extension started looks the same), so the tab shows the shared text
- another window of the folder may send what a dead window left before that window is back: its new tab then gets a copy that nothing needed

## Messages
JSON-RPC with `Content-Length`, as before. Notifications, except `hello` and `save`.

| plugin to client | |
|---|---|
| `hello {pid, resuming?: [tab]}` | first; answered with the client's `pid`. `resuming`: this editor [brings texts back](#an-editor-that-brings-texts-back), now these tabs' |
| `open {tab, uri, text, resume?: {turn, seen}, restored?: tab}` | |
| `change {tab, region or text, point?}` | `point` (cursor) tells where among equal characters the change was |
| `unreadable {tab, line}`, `unreadableResume {tab, uri, resume, line}` | for `change` and a resuming `open` whose text an editor cannot send as it is not UTF-8 (Emacs); the client makes the same of one that it cannot read. `line` from 0 |
| `applied {tab, seen}` | after each patch that was applied |
| `save {tab, text}` | an error if the client has another `text`: then report the whole text and save again |
| `cursor {tab, ranges}` | |
| `close {tab, discard, drop?}` | `discard`: the user chose to leave the buffer unsaved; a signal that ends the editor is no such choice. `drop`: the editor writes the file itself, so what has no answer is forgotten |

| client to plugin | |
|---|---|
| `opened {tab}` | the daemon shares it |
| `patch {tab, turn, delta}`, `resend {tab}` | |
| `stopped {tab, why}` | no longer shared: an ordinary buffer again; say why, try again at the next save. By itself, as once a daemon runs, a plugin shares a buffer anew only over a text that it was made from (the file has its text, or one that it had): else what the buffer lacks would count as deleted. In Emacs, one without unsaved text takes the file's first |
| `connected {up, why?}` | not while a daemon that was found has yet to answer; `why`: the daemon is too old; the tabs wait for the one that replaces it. Said again after a refused resume if the daemon is there, so that the plugin tries to share it anew |
| `unreadable {tab, line}` | a `change`, or an `open` that resumes, held bytes that are not UTF-8, first on this line. Said once, until a `change` with the whole text can be read. An `open` that resumes goes on from the journal's text, never from a newer one of the file, which would count as the user having deleted what others typed |
| `copied {uri, file}` or `{file, unreadable}` | what an ended editor left was not put into the file; it is in `file`. `unreadable`: a journal that the client could not read is now `file` |
| `cursor {…}` | as from the daemon; held while a patch is on its way in its tab, and only the newest of each person |

versions
- old plugin, new client: without `--session` it passes bytes on; new plugin, old client: it refuses `--session`, and the plugin says to update TeamTypeV
- new client, old daemon: `connected` says that the daemon needs an update

## Which version the text is
A text alone does not tell which of equal characters is meant, so `open` names the version of the document that its text came from.
- the daemon saves per session, in the transaction that saves `n`: the `heads` that the editor's text had after edit `n`, and the edits it has sent the editor since (`ahead`, at most 64 KiB; else no version). Removed with the session
- `applied` with `version: true` answers `{n, version: {heads, ahead}}`; the client drops the edits of `ahead` that `base` already has, journals the rest, and names it in the next `open`
- the daemon sends what was typed since that version; without it, or if the text there differs (another share, a folder made anew), it compares the texts
- store layout 4; the unreleased layouts before are refused
- old plugins do not ask, and are answered as before

## Who numbers edits
The client: a new session name for each `open` it sends the daemon, edits 1, 2, … 1 change of the plugin is 1 edit for each separate place that it changed (at most 32), and at least 1: an empty one makes the daemon send again what that change crossed.

## What the client keeps
per tab
- `base`: the editor's text as of the last edit that the daemon has answered
- `log`: what happened in the editor after `base`, in order: typed changes and applied patches
- patches sent to the plugin and not yet applied or crossed; at most 1 while the editor does not answer
- what the daemon sends meanwhile, composed into 1 patch, and the cursors of others in that file. It is sent, and journaled, once the editor has applied the first, and dropped if the editor reports a change instead, as the daemon then sends it again. So an editor that was stopped gets what it missed as 1 patch, and what the client keeps for it does not grow with the number of edits
  - the composed patch counts as that many patches of the daemon: an edit names its revision by this count, and the journal records it
  - the daemon still queues every patch that no edit of the editor has named
  - measured with 1 MB of text and 50 000 missed edits on 19 000 lines: the editor had the present text after 0.3 s (Neovim), 6 s (Emacs), 1.5 s (VS Code), not 460, 1090 and 150 s
- `session`, `turn`, `seen`
- a journal file `.teamtypev/tabs/<tab>`, appended **before** anything it describes leaves the client
  - not synced to disk: it has to outlive the process, not the computer
  - a torn last line is cut off: nothing that depends on it has left
  - the first line is the format, `{"format":1}`. A journal of another format, or with a whole line that cannot be read or does not fit, is moved to `.teamtypev/trash` as it is, and the plugin is told where: nothing after such a line is ever dropped unsaid
  - where no copy can be written, it stays, and the plugin is told where it is. One with no whole record (empty, or a torn first line) is removed unsaid
  - an editor that resumes is refused then and keeps its buffer. Never resume from the records before the bad line: a buffer with more than they say would lose it, as the client cannot tell that they are older
  - a copy in the trash is made only under a free name, also between processes
  - a copy that the client makes prunes nothing, lest it take an earlier one whose journal is gone; the daemon's next mass deletion prunes to the limits of `trash.rs`, also such copies
  - rewritten as 1 record once it has grown past the text
- a next file `<tab>.new` that a client killed in a rewrite left goes after 60 s
- who may hold, write, replace and remove it, and in which order with its lock: the doc comment of `Journals` in `editor_session_shell.rs`, to be followed by every change there

What an editor that is gone left is sent by a core and a daemon connection of its own: the daemon transforms 1 file of 1 connection, and the client's editor may have the same file open.

## The fact it rests on
A patch is passed on only if the daemon made it after all edits sent, and the daemon sends only what it has saved. So a patch that the editor applied before change `n+1` was made by a daemon that had saved at most `n`, and after a change that the daemon has not saved, the editor got no patch. So with `applied = n`: the text before change `n+1` is right to open with, and the changes after it apply to it as they are.
The daemon's answer to that `open` crosses them and comes again, transformed, as after any typing.

## Deaths
| what dies | what happens |
|---|---|
| daemon | the client keeps taking changes; once every patch sent is applied or crossed, and the daemon is back: `applied(session)` = `n`, fold `log` up to change `n+1` into `base`, `open` `base` under a new session, send the rest |
| client | the plugin resumes. The journal gives the editor's text as of the last change that was recorded; `seen` tells which recorded patches it applied after that; the difference to the plugin's text is exactly what was typed and lost; it is 1 change. Then as after a daemon's death |
| both | the same; the new client waits for the daemon |
| editor | the client sends what it has, waits 2 s for the answers (300 ms if the editor brings texts back), closes. Without a daemon it keeps the journal and ends, unless `discard` |
| editor and client | what the client had not read is lost with the editor; what it recorded waits for a later client of the folder, which sees that `pid` is gone |

- no journal although `turn` or `seen` is not 0, or counts that the journal cannot explain: `stopped`, never a guess
- what an ended editor left is sent only if the file and the document still have the text it was typed into; else it goes to `.teamtypev/trash` as a text file (`copied`): the user may have put it in by hand, or checked out another file
- a patch counts only after the `open` of its session is answered: before, it may be of an earlier tab of the file
- `applied` = `null`: nothing of the session arrived, or the daemon forgot it (30 days, or 10 000 sessions): from `base`; a left journal that old goes to the trash too

## Saving without a daemon
The client takes the store's lock, runs the daemon's document actor in its own process, without peers and reachable only by itself, sends what has no answer by the same names, saves, and lets go. So the merge, the dedup and the write are the daemon's.
- a daemon that starts meanwhile waits for the lock (marker `.teamtypev/saving`, at most 30 s)
- the lock is taken, or a daemon just answers at its socket: one starts or ends, or another client saves. The save waits, and the client tries again each second, to connect or else to save itself, until the editor gives up on the daemon; `teamtypev save` gives up after 10 s
- neither a daemon nor the saved data can be used (damaged, newer version, full disk): the save fails ([who writes](#who-writes-a-shared-file))
- a save whose daemon goes away is asked of the next one, or made without one
- while a daemon that was found has not answered `hello`, the save waits for it: it holds the lock
- no save holds the lock longer than 25 s: the program ends, whatever blocks it
- `teamtypev save FILE` does the same for an editor without a session ([below](#teamtypev-save))

### `teamtypev save`
Stdin, with its length: `{base, text, session, sent}`; `sent` is a list of `{session, n, text}`. What the editor gets: however often a run fails or is killed, it may run `save` again, with the same text or a newer one, and each typed character is in the file once.
- `base`: the text last in common with TeamTypeV. Unchanged until a run exits with 0; then it is that run's `text`, and `sent` is empty
- `session`: a new random name in each run, for the 1 edit of that run. A name cannot be used again
- 1 `save` per file at a time: start the next only after the process of the previous one has ended, so that their outcomes come in order
- `sent`, oldest first: the edits of the editor's own session that have no answer (`text`: the editor's after edit `n`), then `{session, n: 1, text}` of each run since that did not exit with 0. The editor adds a run's entry before it starts it, if it keeps this beyond its own end
- as long as `sent` is not empty, run `save` even if the text is `base` again
- until a run exits with 0, the editor does not write the file itself. Except in a folder without `.teamtypev/doc/store` and without a daemon, as one that was never shared: no run can have stored anything there, and each fails. The Obsidian plugin looks for that path, so tell its owner before it changes
- reload the file into the editor only while `sent` is empty and the editor's text is `base`, else typing that is not saved yet is replaced, or others' text comes twice; `base` is then what it loaded
- an editor that connects again instead asks `applied` for each session of `sent`, takes the last text that was applied as `base`, and stores `base` and `sent = []` before `open`, which makes the daemon forget what it asked about

How: the run asks `applied` for each session of `sent`, which also bars what is still on its way, and starts from the last text that was applied. The daemon saves what it was asked about before it answers, so that no later daemon opens it either. It asks on a connection of its own, and sends no `close`, as both would make the daemon forget what the next run must learn. Limit: sessions are forgotten after 30 days (when a daemon loads the saved data) or after 10 000 newer ones; a run after that may double what an earlier one brought. Limit: the time grows with the file and with what changed; a release build took 10 s for a run that changes each of 18 000 lines (1 MB), and 17 s for a later one after others changed each of those lines too, of 25 s. Nearly all of it is the history library, about 0.5 ms per changed place.

## Other cases
- refused edit: ask `applied`, fold, `open` again, send the difference from `base` to the editor's text as 1 change; refused again: `stopped`
- refused `open`: Git runs: again in 1 s; else `stopped`
- file changed on disk, or peers edited, while disconnected: it is in the daemon's document; the `open` brings it as a patch
- file deleted while disconnected: `stopped`, not created again
- undo: the plugin's; its result is a change like any other
- 2 editors on 1 file: 2 clients, 2 tabs; the daemon transforms between them, as before
- `close` without a daemon: the client keeps the tab until its changes are answered; a new tab of the same file waits for it
- a journal that cannot be written (full disk): `stopped`, with the system's reason. A journal goes only once its text is answered, a copy of it is written, or the user gave it up: typing with no answer is copied also when its buffer is `stopped`, and where the copy fails too, the journal stays for a later client, which only the log says. A text that has a copy in the trash gets no second one, so a journal that cannot be removed (a read-only `tabs/`) does not fill the trash. Of a moved folder the copy goes by the file's name

## Attacks on the design
| counterexample | answer |
|---|---|
| client dies with changes the daemon has not seen, after patches that the editor may or may not have applied | patches are recorded before they are sent, and `seen` says how many of them came before the lost changes |
| the plugin reports while a patch is on its way | `turn` differs, both sides drop it, the daemon sends it again |
| a buffer holds bytes that are not UTF-8, so its messages cannot be decoded | the client goes on. Such a `change` ends a turn and says nothing of the text: nothing is sent into the tab until a whole one can be read, and a part of the text is answered with `resend`. Its `save` gets an error; its `open` gets `stopped`, but one that resumes goes on from the journal's text |
| the plugin changes nothing but drops a patch | an empty edit, so the daemon sends it again |
| the daemon dies while a patch is on its way to the editor | the client opens only once it knows whether it was applied |
| the client dies between `applied` and the new `open` | the fold and the new name are recorded before `open`; the daemon answers `null` for it: from `base` |
| the client dies, the old one's patch is still unread in the editor | the plugin ignores the old connection; the patch counts as not applied |
| another editor's client takes a journal that is about to be resumed | only journals of a `pid` that is gone, and each is locked |
| 2 clients send the same left journal, which then stands twice: one opened the file, then locked it after its holder had replaced it | a lock counts only on the file that is at the path |
| the daemon's `open` patch arrives while typed changes are unsent | they are sent with the `open`, so the patch is crossed |

found by the simulation, not by reading
| found | answer |
|---|---|
| a file the daemon refused could not be saved, and its text was in a journal | shared and journaled only from `opened` |
| a left journal waits behind the client's own tab of the same file, for ever | its own connection |
| after a reconnect, deleted words return: the daemon's `open` compared lines | `kept_diff` |
| several places in 1 report, sent as 1 change, delete and retype what lies between | 1 edit per place |

## What the simulation shows
2 editors, 1 peer and a program, 500 random steps with kills of each part, 20 000 seeds
- never: lost text (a copy in the trash counts as kept), unequal texts, a buffer given up, a word there twice, one person's words at 1 place out of order
- it cannot express an `open` that overtakes the daemon's reading of a changed file: its editors never write the file themselves, and its client opens with its own `base`, not the file's text. That fault is tested at the daemon only; the order check has seen nothing but what undo moves
- 88 seeds (0.4%), and 99 with editors that bring texts back: a word torn that stays whole if the same actions, each on what its author saw then, are replayed in Automerge alone, with either side arriving first. A torn word that is torn there too is not counted
  - cause: the editor protocol places by position, with no anchor. `ab⏎`: others add `z ` after the line break and then delete the break, while the editor types `c` at the start of line 2; result `abz c`, Automerge `abcz `
  - closing it needs anchors in the editor protocol, or the client working on the Automerge document
- what an ended editor deleted may stay, as its text is then only a copy
- 1 editor silent for 1100 steps while the others go on never has 2 patches waiting; 100 seeds, 3 of which end with a known torn word, about as many as with a patch per edit
- each of the 2 tests (editors that bring texts back, or do not) runs 300 seeds, the second 3 more; any failure but a known torn word fails it
- with editors that bring texts back: nothing doubled; none lost without a copy; a copy for 3179 of 5202 texts brought back (20 000 seeds), many more than in use, as the simulated backups are mostly old. A client that instead takes what differs for typed doubles text, loses it and brings deleted text back
- in 100 more seeds an editor also ends, now and then, once a patch is in its text and before `applied`; one that reports then doubles that text
- a seed fixes the whole run, the clock included, so that a failure can be run again and counts compare; a test runs seeds twice and compares their traces
- of 20 000 seeds with editors that bring texts back, 19 end with text returned (see Limits) and 101 with a torn word; of those with editors that do not, 89 with a torn word; nothing doubled
- it fails on each broken rule tried: unnumbered edits, no version in `open` or in `applied`, `seen` ignored, any patch passed on, no empty edit, journal after sending, `open` with the editor's text, 1 change per report, no `kept_diff`, a patch over an unreported change; a unit test fails without the wait for patches

## Limits
- an `open` without a version, so every first `open` of a tab, brought back or not, is compared as text with the document: what the editor deletes before `opened`, of text that the daemon's patches move meanwhile, can return (19 of 20 000 seeds with editors that bring texts back)
- typing without a pause delays others' changes, as before
- the client still handles the whole text per change: its time per key grows with the file (20 keys in 1 MB reach the disk in 0.2 s, release build)
- a daemon that forgot a session while it had an unanswered edit: that edit may be there twice
- an editor that stops reading grows the client's memory
- once an editor wrote the file itself past a hung daemon, what that daemon had already received may be there twice when it goes on. An editor does so after `:w!`, or after `:w` of a file that is no longer shared as its client died more than 3 times in a minute: it merges its edits with a file that holds them. Telling it to drop them needs a way to reach it
- without a daemon the files are written only at a save
- keys typed in VS Code while a killed extension host comes back go to a copy, with the message
- what VS Code had not backed up when it was killed (it does so 1 s after the last change) is sent from the journal, and goes to a copy, with the message, if the file or the document changed meanwhile
- for up to 5 s after a rename by VS Code failed, a new file made and opened at its target stays an unshared `file:` tab, without a message
- a reload or a quit of VS Code within those 5 s does not bring the closed shared tab back; its text is saved
- a restored tab whose old journal another client holds gets a copy and the message also where nothing is lost, as that client may not send it (about 350 of 3180 copies in the simulation)
- a tab of VS Code that the user closed just before quitting, or that 2 activations did not show, may leave a journal for 29 days
- others' text waits in a buffer for as long as such a command lasts, without a time limit: a minibuffer left open, or a `query-replace` not answered, in Emacs; a command line, an operator that waits, or a selection in visual or select mode, except for changes wholly below it, in Neovim
- VS Code's "Save As" from a shared tab writes nothing; its "Show Local" button was not tried. So it was before the session too
- a window of VS Code reloaded in the middle of a handover may make a copy that is not needed, and a `tabs/` that cannot be written repeats the message of a copy
- the daemon keeps what an editor has not read: about 97 MB for 50,000 missed edits
- after a refused resume whose file has text that the buffer lacks, a modified buffer stays unshared until the user reloads it or saves; saving, after the question, replaces others' text. So does `:w!` over a split character
- Emacs stays unshared after its client ended 4 times in a row; not tried: saving then
- not tried: latin1 or binary files together with the handling of bytes that are not UTF-8, and what moves marks with a mapping
