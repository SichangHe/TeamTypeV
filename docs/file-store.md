<!--
SPDX-FileCopyrightText: 2026 TeamTypeV contributors

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Shared files and the store
(authored by agents unless marked 🧑)

Step 3 of the [robustness plan](robustness.md).

🧑 "find the smallest set of simple rules that covers every case, instead of adding a special rule per bug"

- `file_core.rs`: rules, pure, proved; `store.rs`: SQLite; `files.rs`: looks, asks, acts
- `start.rs`: conversion, damaged store, the daemon's id

6 rules
- 1 saved base per file, shared or displaced: the saved document has all text up to it
  - any other content is a change made from the base; merge it, and it is the base
  - saved with it: the document's heads then, and what it had more (`Origin`); so Automerge tells what was typed since. Two texts do not: a kept word between two edits looked new, and a program's deletion of it was undone
- a content that differs from the base counts only when it is quiet: 2 looks, 200 ms apart, same content, nothing changed in between
  - 2 s apart if the file went, is empty, or is no UTF-8 text (half written, it may end inside a character); until it counts nothing changes, and nothing is written
  - a file that has text but never rests counts after 2 s all the same; an empty, missing or half written one never does
  - after more than 2 s without a look, these 2 s start anew: 1 look never counts
- save, then act: document, file states and applied edits in 1 transaction, before a file, answer or message leaves
  - only the store waits for the disk itself; a shared file is a copy that the store can restore (see "power cut")
- a file is replaced only by an exchange, which keeps the old one; whether it happened is told by what is there, never by what is missing
- if you cannot tell, keep every version and undo nothing
- whatever is left to do is known with a time for it, later than now: files to look at, failed saves, displaced files
  - after a failure the pause grows, from 0.2 s up to 1 minute, or 5 s for a save; the user is told once

what the store has of a file: hashes, and the heads at which the document has that text
- the bytes only of a content that the document never had as it is (`Origin::is_text`): merged from other programs, or binary; until the next write
- it finds the texts when it opens, by their hash; if one is missing, the store is damaged
- unneeded contents go once 256 KB were added; free pages go back to the disk once they are more than half

1 procedure, `Files::reconcile`, for every cause: watcher, peer, editor, rescan, end of Git, retry, timer, restart
- not after each message while others wait, but every 50 ms: answers and peers come first

interface for `daemon.rs`: `Files` owns the document
| call | when |
|---|---|
| `open(folder, now, actor, label)` | once, by `start::open` |
| `edit(path, delta, (session, n))`, `put(path, content)`, `receive(message, peer)` | an editor, the daemon itself, a peer changes the document |
| `open_text(path, text)` | an editor opens a file that nobody shared yet |
| `begin_session`, `forget_session` | an editor names its edits; `named_edits.rs` says it is over |
| `reconcile(now, seen, joining)` | the watcher named files (`seen`), or `wake_at()` came; not while Git runs or the folder is gone |
| `look_at_all()`, then `reconcile` with all files on the disk | after start, Git, lost events, a finished first join |
| `saved()` | before anything leaves; gives `message(peer)`, `all_sent(peer)`, `heads()` |
| `changes()` | what others changed, in order; `outbox.rs` queues it for the editors and hands nothing over without a `Saved` |
| `wake_at()`, `doc()` | the timer; reading |

mistakes that the types rule out
- send, answer or tell editors what is not saved: only `Saved` gives it, or lets an outbox hand it over, and the document cannot change while it exists
- save the document elsewhere so that the store misses it: nobody else gets it to change, and the store saves from its own heads
- tell editors a peer's and another program's changes in the wrong order: they are 1 list
- forget which files a peer or an editor changed, or what failed: `Files` knows
- apply a numbered edit twice, or after a gap
- write to `.git` or outside of the folder

edits of an editor (step 4 builds on this)
- numbered (session, n), from 1, without gaps
- n applied already: `Ok(false)`; a gap, no such text, or it does not fit: an error; both change nothing
  - after an error the next edit gets this n
- `applied(session)`: the last n, 0 before the first, none for an unknown or forgotten session; an editor may be told once it is saved; it sends all after it again, also after a restart
- forgetting sessions
  - `named_edits.rs` says which, by the rules of the [editor protocol](../book/src/editor-plugin-dev-guide.md)
  - at a start: those without an edit for 30 days
  - a forgotten one that comes back is refused, since it is not known: the editor opens the file anew

mistakes that they do not rule out
- call `reconcile` while Git runs, or from the wrong clock; not to call it at `wake_at()`; to throw away what `message` or `changes` gave
- another `actor` after a restart: text typed here before then counts as someone else's
- list the folder while a directory in it cannot be read, and not list it again later: new files there stay unknown
- `doc()` shows text that is not saved yet; `heads()` for Git therefore is in `Saved`

states
- shared file: `Clean(base)`, or `Intent(base, new, name, identity)` while it may be exchanged
- displaced file: `base`; watched like a shared one, for 2 minutes, and as long as a program has it open to write
  - so late writes through a handle are merged
  - goes after 50 ms if surely nobody has it open to write: Linux gives a read lease only then (`crates/file-lease`)
    - not by counting who opens and closes it (`inotify`): 2 programs that open it at once look like 1, though both closes are told, and a close comes late while a program lists open files; so a file went that a program still wrote to, in 8 of 120 simulated runs beside a program that reads the files
    - so nearly none reach the disk while someone types; Linux may write a file there within seconds
    - not told: a file of another user, macOS, and file systems not known to be of this computer only, such as network disks and containers' `overlay`
  - more than 16 MB or 1000 of them: the oldest go after 5 s, if nobody has them open
  - who has it open, where no lease tells: `/proc` on Linux (10 ms), `lsof` on macOS (seconds); asked only when one is about to go, on a thread of its own, every 10 s at most for the same one, and for at most 1/50 of the time; the next look takes the answer
  - it does not tell: none go until there are too many; then the oldest that are older than 2 minutes, and a program that still writes to one of these loses that. Cost: up to 16 MB or 1000 files, looked at 5 times per s

look at the shared file (`Clean`)
- the base, and the document has other text: stage, `Intent`, save, exchange; no wait, so typing is fast
  - with a base only `EXCHANGE`; without one only where no file is, once that is quiet
- other content, quiet: merge
- first join, the user's own differing file, quiet: moved to a free name next to it

was it exchanged? (`Intent` after a kill or an error; else the system said so)
- the staged file is under its staged name: no; it is in the place of the shared one: yes
  - known by identity: inode number and time of making
- the staged name has the base: yes
- identities say nothing (copied folder): the place has `new`, or the base, and the staged name nothing else: that
- else: each version gets a conflict copy, the document's text goes on the disk, the user is told
- then the file under the staged name is watched, from the base that this says; if it never was in the place of a shared file, it goes at once, unless a program has it open

| event | effect |
|---|---|
| changed, created, renamed over, deleted | merged once quiet |
| same text added at the same place on both sides | once; also whole lines after which one side goes on, if they are not blank; else both stay |
| the outside text at a place begins with what was typed here since the base (killed before it wrote the file, and the editor wrote it, with more) | once, if it is not blank; Automerge knows who typed what since the base; text of others there stays |
| not UTF-8 | takes the place; text changed since the base goes to a conflict copy |
| deleted here, changed there: a program and the document | the change wins; 2 people: see below |
| exchange or staging fails, disk full, save fails | nothing leaves; memory goes on; tried again, saving first; at most 1 staged file for each shared one |
| Git runs | do not call; afterwards all files |
| subfolder on another disk | outside changes arrive; writing there fails as it does today, and the user is told once |
| new file | permissions 0666 less the umask (today 0600); an existing file keeps its own |
| owner, group, ACL, extended attributes | not kept, as today: the file belongs to who runs the daemon |
| folder missing or replaced, its disk or one below gone, I/O error | nothing |
| directory, link, no permission | nothing until it is a file again or gone; if displaced: kept as `.teamtypev/lost-*` |
| store, its log or its lock removed or replaced | saves fail, so nothing leaves |
| store or its folder missing or empty at the start, though `.teamtypev/key` says that it was shared | starts anew with the files on the disk, and says so |
| second daemon | refused after 1.5 s (a program that a killed daemon was starting has its lock and socket for a moment more), before it reads, lists or deletes; an older one has no lock and is known by its socket, so one that starts in the same moment is not noticed |
| a save without a daemon (`teamtypev client --session`, `teamtypev save`) | it holds the same lock with the marker `saving`; a daemon that starts meanwhile waits for it, at most 30 s |
| new store | staged files go to `.teamtypev/lost-*` |

killed
- before the save of an edit: not answered, so sent again; its number tells whether it was applied
- while staging: a staged file that the store does not know is deleted
- between the save of `Intent` and the next save, up to 2 s after the exchange: see above
- after a merge, before its save: neither is saved; done again from the same base

power cut, system crash (a kill loses none of this: what a program wrote is there for all others)
- store: WAL, `synchronous=FULL` (macOS also `fullfsync`): a finished save stays
- shared files: not waited for, so afterwards one may be empty, cut off, old or new, and a move or removal done or not
  - the store notes each file whose last content, the daemon's or another program's, is not surely on the disk (`file.synced`: when the file last changed before it went there; one that changed later, even to the same content, may not be there), and which start of the computer it is (`boot`)
  - a file goes there (`fsync`, with its directory) once it stayed the same for 10 s, and at an orderly stop; that clears the note
- first start of the daemon after the computer started: each noted file is judged before the rules above, once
  - what is staged tells what cannot be in the place: an exchange happens to both names or to none
  - a content that the store knows (intended, base, displaced, the document's): it is the base, goes on as always
  - missing, but a file of this name was on the disk: somebody deleted it. An exchange leaves no moment without a file, so only a new file, or one that another program wrote just before, can vanish (`file.synced`, also below 0)
  - written since the computer started (time of change and time of writing): it counts, merged from the nearest known content. If shared text goes with it, the text from before is kept as `.teamtypev/lost-*`, and the user is told: they may have typed on in a torn file
  - changed since, but written before (moved here, or other permissions): it counts if all of the nearest known content is in it, and it cannot be a torn one: only bytes of a known one, or zeros
  - else nobody can tell, such as a change after the kill and before the restart, a text with new zeros, or one with a part of what came after the nearest known content: the document's text is written, what was there is kept as `lost-*`, and the user is told
  - staged and displaced files: never merged, since an undone exchange swaps them; known ones go, others are kept as `lost-*`
  - "since": after the start of the kernel and 1 minute, in which file systems finish what a power cut interrupted; not in the future. A clock that runs behind until it has a network: nobody can tell, both are kept. One that ran ahead before the restart: a torn file can pass as the user's; the copy has the rest
- not noted: as after a kill; a change is another program's
- tested by simulation only: no power was cut

times, measured
- from emptying a file to its new text: Vim, Neovim, Emacs, shells under 1 ms (`strace`)
- from renaming it away to making it: Neovim waits 2 `fsync`; over 150 ms seen on a busy disk, and with only 200 ms the file doubled once in 1200 saves
- one typed character, on a busy server with a SATA SSD (`fsync` 0.4 ms), at 20 per second; `cost_of_typing`
  - can be answered after 0.5 ms; 50 KB: 0.6 ms; 1 MB: 1.7 ms
  - is in the file after 2.2 ms; 50 KB: 2.8 ms; 1 MB: 24 ms
- estimate, not measured: 5 ms per `fsync` make that 25 ms, a hard disk 60 ms or more
- bytes that reach the disk while 1 person types 5 characters per second (MB per minute; ext4, by `/proc/PID/io`); main waits for no `fsync`
  - 50 KB: 3 (main 1), nearly all of it the store's log, of which each save takes 4 KB or more
    - 1 save per write, before it; that the file is in its place is saved with the next one, or after 2 s. Saved right away it was 5
  - 1 MB: 4 to 39, mostly 8 to 30 (main 8 to 23); the rest is what Linux writes back before it is replaced
- 3000 new files of 1.4 KB: written in 1.1 to 2.0 s (today 1.0 s); first look at all 0.12 s; later looks at all 0.6 s, then 0.2 s (today 0.4 s)
- who typed each character, asked only when both sides changed a file: 0.15 s for 1 MB
- another program's change reaches the document 0.2 s later than today, a deletion 2 s; a peer's new file is on the disk 0.2 s later

- the whole program, 20 characters per second typed in 1 file, against the version before the store (busy server, median and 95th percentile)
  - answered after 3.2 and 11 ms (before 2.1 and 3.1); 50 KB: 3.8 and 4.8 (2.8 and 3.9); 1 MB: 31 and 72 (24 and 28)
  - 3000 files of 1.4 KB: 5 to 7 s of work at the first start (before 3 s), 2 s at the next one (2.4 s)

limits
- 2 people type at the same place, neither knowing the other's last key: a word of one can be inside the other's; nothing is lost
- a program that has read the file, and writes it whole after a peer's text came: takes that text away
  - Neovim without the plugin does (1 line every 3 to 10 saves, while a peer types 30 per second); Vim refuses, Emacs and VS Code should too (not tried)
- a save that leaves the file missing or empty for over 2 s: it is so for others too, for a moment; a peer's change to a file missing for so long makes it there twice
- power cut
  - what another program saved in the last 10 s, and the daemon has not merged yet: may be lost or torn, as without TeamTypeV; torn before the daemon looked at it, over a file noted as on the disk, it is taken for a deletion
  - a file deleted just before may be back
  - a new file that somebody deletes after the restart, before the daemon runs, comes back; the user is told
  - the disk was pulled or its image restored, while the computer went on: not noticed
- where no lease tells who writes: a late write by a program of another user, or through memory-mapped files, after 2 minutes is lost
- 2 people type the same at the same place at the same moment: it is there once
- both sides have the same change, and one typed on in its last line: that line is there twice (losing `- a` because of `- apple` would be worse)
- after a kill, the editor wrote the file itself: text typed here is there twice if the editor also changed something before or inside it, and so is a peer's text right after it that the editor already had
- a file that a program saves by renaming it away for over 0.2 s, that nobody shared yet, and a peer's new file of the same name just then: the program writes over it
- another folder put in the place of a subfolder on the same disk: its files count as deleted
- a disk that lies about `fsync`
- a missing file counts only when its directory rests

kept beside it: `trash`, `.teamtypev/joining`, `marker-id`, merging same-name files of 2 peers (`document.rs`)

changed on purpose
- deleted by another program, changed in the document, or the other way: the whole changed text stays

deleted by one person while another changes it, neither knowing (both documents have it before they meet)
- it is gone for both, as before: Automerge drops what is in a deleted text; not redesigned now
- the computer that has the change, puts the whole text in `.teamtypev/trash`, whatever its length, and tells its user where (`Document::take_lost_texts`)
- a program of before does not

conversion, once (`start.rs`)
- an older program refuses: `.teamtypev/doc` is a directory with `store`, `staged/` and a `README`
  - tried with an old 0.9.2 and with main: `share` stops with "Could not read file '.../.teamtypev/doc'"
  - `share --init`, which discards the history anyway, starts; main's moves the store to `.teamtypev/.tmp*/`
- build it as `doc.new`, exchange it with `doc` in 1 step, keep the old file as `doc.before-store`
- a file without old record: base is the document's text
- pending: base from `.teamtype/base/<own id>/`, else from the record
- `displaced-*` not marked as merged, and `removed-*`: staged, in `displaced` with their base
  - without a base nobody knows what was changed: kept as `.teamtypev/lost-*`, and the user is told
- a damaged `pending-writes`: taken as none, as the older program did
- the old files stay for 30 days after the conversion, for [the way back](../book/src/offline-support.md); the next start then removes them
- then remove `.teamtype/base/` and `.teamtype/merged/` from the document
- killed old daemon, then an outside change, then the update: may double text once; the old files do not tell

checks
- `verification/inplace/check_file.sh`: proof, and 16 broken versions that it rejects
  - each change merged once, from its base, in shared and displaced files; nothing deleted that is unmerged or open; from any kill 1 quiet look ends in `Clean`
  - assumes: a quiet look is no half save; files as the programs left them, so kills only: after a power cut `files.rs` first makes that true (`check_after_power_cut`); `files.rs` keeps the order; merging, which is tested against a model
- `files_sim_tests.rs`: real files, store, document; the daemon is called only for what a watcher names, late or not at all, and at `wake_at`
  - other programs, kills, power cuts (unsynced files empty, cut off, old or new, moves done or not), failures that pass or last, pauses, Git, links, a first join, a second daemon between any 2 disk accesses
  - in the end, without help: each typed character is there once unless deleted, on the disk and at the peer
  - after each call: `wake_at` is later; no save shorter than the wait counted half done; staged files do not pile up
- `check_file_mount.sh`: a subfolder on another disk, then without it
- `files_real_tests.rs`: Vim, Neovim, Emacs, `sed -i`, Git, shells save hundreds of times while a peer types
- `check_file_sim.sh`: breaks the rules, the order and the saves; the simulation or the tests must notice
