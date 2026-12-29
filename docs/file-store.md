<!--
SPDX-FileCopyrightText: 2026 TeamTypeV contributors

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Shared files and the store
(authored by agents unless marked 🧑)

Step 3 of the [robustness plan](robustness.md). Built and tested; the daemon does not use it yet.

🧑 "find the smallest set of simple rules that covers every case, instead of adding a special rule per bug"

- rules: `file_core.rs`, pure, proved; `store.rs`: SQLite; `files.rs`: looks, asks the rules, acts

5 rules
- 1 saved base per file, shared or displaced: the saved document has all text up to it
  - any other content is a change made from the base; merge it, and it is the base
- a content that differs from the base counts only when it is quiet: 2 looks, 200 ms apart, same content, nothing changed in between
  - so does a missing file; until then nothing changes, and nothing is written
  - a file with text that never rests counts after 2 s all the same; an empty or missing one never does
- save, then act: document, file states and applied edits in 1 transaction, before a file, answer or message leaves
  - moves of files are on the disk itself (`fsync` of their directories) before a save tells of them
- a file is replaced only by an exchange, which keeps the old one; whether it happened is told by what is there, never by what is missing
- if you cannot tell, keep every version and undo nothing

1 procedure, `Files::reconcile(paths)`, for every cause: watcher, peer, editor, rescan, end of Git, retry, timer (`wake_at`), restart

states
- shared file: `Clean(base)`, or `Intent(base, new, name, identity)` while it may be exchanged
- displaced file: `base`; watched like a shared one, for 2 minutes, and as long as a program has it open to write
  - so what a program writes late, through a handle, is merged
  - more than 64 MB or 1000 of them: the oldest go after 5 s, if nobody has them open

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
- then the file under the staged name is watched, from the base that this says

| event | effect |
|---|---|
| changed, created, renamed over, deleted | merged once quiet |
| same change on both sides, one typed on | once: at the same place, a text and its beginning are 1 change |
| not UTF-8 | takes the place; text changed since the base goes to a conflict copy |
| deleted here, changed there | the change wins |
| exchange or staging fails, disk full, save fails | nothing leaves; memory goes on; the next call saves first, then stages |
| Git runs | do not call; afterwards reconcile all files |
| folder missing or replaced, its disk or one below gone, I/O error | nothing |
| directory, link, no permission | nothing; if displaced: kept as `.teamtypev/lost-*` |
| store, its log or its lock removed or replaced | saves fail, so nothing leaves |
| second daemon | refused, before it reads, lists or deletes |
| new store | staged files go to `.teamtypev/lost-*` |

killed
- before the save of an edit: not answered, so the editor sends it again; its number tells whether it was applied
- while staging: a staged file that the store does not know is deleted; only the daemon wrote it
- between the save of `Intent` and the next save: see above
- after a merge, before its save: neither is saved; done again from the same base

power cut
- assumed: the disk keeps what `fsync` returned for
- WAL, `synchronous=FULL` (macOS also `fullfsync`): a finished save stays
- not tested: no power was cut

times, measured
- from emptying or renaming a file to its new text: Vim, Neovim, Emacs, shell under 1 ms (`strace`); so 200 ms has room for a slow disk
- TYPING_COST
- estimate, not measured: 5 ms per `fsync` make that 25 ms, a hard disk 60 ms or more
- another program's change reaches the document 0.2 s later than today; a peer's new file is on the disk 0.2 s later

limits
- a program that has read the file, and writes it whole after a peer's text came: takes that text away
  - Neovim without the plugin does (REAL_NVIM); Vim, VS Code and Emacs ask first
- a save that pauses longer than 200 ms while the file is missing or empty: others see it deleted or empty for a moment; a peer's change to a file missing for so long makes it there twice
- a late write by a program of another user, or through memory-mapped files, or on macOS, after 2 minutes: lost
- 2 people type the same at the same place at the same moment: it is there once
- a disk that lies about `fsync`
- a missing file counts only when its directory rests

replaces
- `doc`, `save_fully`, torn appends: `change` rows
- `pending-writes`, `mark_pending`, `rebase_pending`, `unmark_batch`: a file is pending if the document differs from its base
- `displaced-*`, `.base`, `removed-*`: staged file, `Intent`, `displaced`
- `.teamtype/base/`, `.teamtype/merged/`, `record_merged_base`: base in the same transaction
- `was_written`, `own_text_on_disk`: identity
- `disk_content`: base; `deferred_writes`, `deferred_removals`: derived
- `open-files`, `check_files_left_open`: only warned
- `disk_core.rs`, `pending_core.rs`

kept: `trash`, `.teamtypev/joining`, `marker-id`, `base_is_gone`, merging same-name files of 2 peers (`document.rs`)

changed on purpose
- deleted on one side, changed on the other: the whole changed text stays; before, a deletion noticed late took it, or left fragments
- text replaced by bytes: unseen text goes to a conflict copy, not only to the history

- `record_common_base` (an editor opens a file nobody has seen): look at the file first, then open; not built

conversion, once, not built yet
- an older program must refuse: `.teamtypev/doc` becomes a directory with `store` and `staged/`
  - tried with an old 0.9.2 and with main: `share` stops with "Could not read file '.../.teamtypev/doc'"
  - `share --init`, which discards the history anyway, starts; main's moves the store to `.teamtypev/.tmp*/`
- build it as `doc.new`, exchange it with `doc` in 1 step, keep the old file as `doc.before-store`; killed before: start again
- a file without old record: base is the document's text, as the old restart assumed
- pending: base from `.teamtype/base/<own id>/`, else from the record; file equals the document: that
- `displaced-*` not marked as merged, and `removed-*`: staged, in `displaced` with their base
- then remove `.teamtype/base/` and `.teamtype/merged/` from the document
- killed old daemon, then an outside change, then the update: may double text once; the old files do not tell

for step 4: `applied(session, last n)`, in the transaction of the edit; `is_applied` before applying; forgetting old sessions is open

checks
- `verification/inplace/check_file.sh`: proof, and 16 broken versions that it rejects
  - each change merged once, from its base, in shared and displaced files; nothing deleted that is unmerged or open; from any kill 1 quiet look ends in `Clean`
  - its other programs save in several steps, keep files open, delete staged files, copy the folder
  - assumes: a quiet look is no half save; `files.rs` keeps the order; merging, which is tested against a model
- `files_sim_tests.rs`: real files, store, document; the same programs, kills, failures, a first join, a second daemon between any 2 disk accesses; each typed character is there once unless deleted
- `files_real_tests.rs`: Vim, Neovim, Emacs, `sed -i`, Git, shells save hundreds of times while a peer types
- `check_file_sim.sh`: breaks the rules, the order and the saves; the simulation or the tests must notice
