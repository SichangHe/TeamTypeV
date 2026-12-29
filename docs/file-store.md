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
- 1 base per file, saved: the saved document has all text up to it
  - other content on disk is a change made from the base; merge it, and it is the base
- save, then act: document, file states and applied edits in 1 transaction, before a file, answer or message leaves
- write a file only by exchange with a staged one, whose name and inode number are saved before
- never trust the result of an exchange: look at the staged name
- if you cannot tell what is there, do nothing

1 procedure, `Files::reconcile(paths)`, for every cause: watcher, peer, editor, rescan, end of Git, retry, restart

states
- `Clean(base)`; no entry: `Clean(no file)`
- `Intent(base, new, staged name + inode)`: may be exchanged; stays until the next look, seconds later
  - so a program that opened the old file before the exchange and writes after it is still merged

look at the staged name (`Intent`)
- the saved inode, or nothing and none was staged (removal): not exchanged, `Clean(base)`
- anything else, or nothing: exchanged, `Clean(new)`; what is there was displaced: merge it from `base` if it differs
- then delete the staged file, after saving

look at the file (`Clean`)
- differs from the base: merge, `Clean(what is there)`, look again
- the same, but the document differs: stage, `Intent`, save, exchange

| event | effect |
|---|---|
| changed, created, renamed over | merge from the base; creation: from no file |
| deleted | merge "no file": the document loses the file, unless someone changed it since |
| same text as the document has | base only |
| not UTF-8 | takes the place; text changed since the base goes to a conflict copy |
| replaced during the exchange | displaced file is merged |
| exchange fails, whole or half | the next look tells; tried again later |
| disk full: staging | nothing happened; the document is ahead; retry |
| save fails | memory goes on, nothing leaves; the next save has everything |
| Git runs | do not call; afterwards reconcile all files |
| first join | a file the sharer has too, with other content: moved to a conflict copy; others wait |
| folder missing or replaced, I/O error | nothing |
| directory, link, no permission | nothing; if displaced: kept as `.teamtypev/lost-*` |
| store removed or replaced | saves fail, so nothing leaves |
| folder copied or restored | inode numbers void: staged file with all of `new` was not exchanged |

killed
- before the save of an edit: not answered, so the editor sends it again; its number tells whether it was applied
- while staging: `Clean` in the store; a staged name no state has is deleted
- after the save of `Intent`: inode there, not exchanged; else exchanged
- after the merge, before its save: neither is saved; done again from the same base
- after the save, before the deletion: no state has the name; deleted
- no text is compared to guess, except in a copied folder

power cut
- assumed: disk keeps what `fsync` returned for; a directory keeps the order of its changes
- WAL, `synchronous=FULL` (macOS also `fullfsync`): a finished save stays
  - NORMAL would do for a kill; after a power cut, peers could know changes that this computer lost and then numbers again
- `fsync` of the staged file before `Intent`, of the directory after the exchange, before the next save
- not tested: no power was cut

cost per typed character, on a busy server with a SATA SSD (`fsync` 0.4 ms); `cargo test -- --ignored cost_of_typing`
- answer possible after 0.5 ms (1 `fsync`; at 1 MB of text 1 ms)
- in the file after 2.3 ms (4 `fsync`); 50 KB: 2.8 ms; 1 MB: 22 ms
- estimate, not measured: a disk with 5 ms per `fsync` needs 20 ms, a hard disk 50 ms or more
  - if too slow: write the file only after a pause in typing; answers need 1 `fsync`
- file contents are in the store up to twice

replaces
- `doc`, `save_fully`, torn appends: `change` rows
- `pending-writes`, `mark_pending`, `rebase_pending`, `unmark_batch`: a file is pending if the document differs from its base
- `displaced-*`, `.base`, `removed-*`, `lost-*` for text: staged file with `Intent`
- `.teamtype/base/`, `.teamtype/merged/`, `record_merged_base`: base in the same transaction
- `was_written`, `own_text_on_disk`: inode
- `disk_content`: base; `deferred_writes`, `deferred_removals`: derived
- `open-files`, `check_files_left_open`: only warned
- `disk_core.rs`, `pending_core.rs`

kept: `trash`, `.teamtypev/joining`, `marker-id`, `base_is_gone`, merging same-name files of 2 peers (`document.rs`)

changed on purpose
- deleted on one side, changed on the other: the whole changed text stays; before, a deletion noticed late took it, or left fragments
- text replaced by bytes: unseen text goes to a conflict copy, not only to the history

left out on purpose
- a write through an old file handle after the look that settles the exchange: lost
- a program that writes a whole file from an old copy
- Git writes a peer's change, and the document changes again before the look: that change is there twice, as today
- `record_common_base` (an editor opens a file nobody has seen): look at the file first, then open

conversion, once, not built yet
- an older program must refuse: `.teamtypev/doc` becomes a directory with `store` and `staged/`
  - tried with an old 0.9.2 and with main: `share` stops with "Could not read file '.../.teamtypev/doc'"
  - `share --init`, which discards the history anyway, starts; main's moves the store to `.teamtypev/.tmp*/`
- build it as `doc.new`, exchange it with `doc` in 1 step, keep the old file as `doc.before-store`; killed before: start again
- a file without old record: base is the document's text, as the old restart assumed
- pending: base from `.teamtype/base/<own id>/`, else from the record; file equals the document: that
- `displaced-*` not marked as merged: staged, `Intent(its .base, what the file has, no such inode)`
- `removed-*`: staged, `Intent(base, no file, none)`
- then remove `.teamtype/base/` and `.teamtype/merged/` from the document
- killed old daemon, then an outside change, then the update: may double text once; the old files do not tell

for step 4: `applied(session, last n)`, in the transaction of the edit; `is_applied` before applying; forgetting old sessions is open

checks
- `verification/inplace/check_file.sh`: proof, and 13 broken versions that it rejects
  - each outside change merged once, from its base; nothing deleted unmerged; from any kill 2 looks end in `Clean`, all merged
  - assumes: looks tell the truth, `files.rs` keeps the order
- `files_sim_tests.rs`: real files, store, document; kills, failures, other programs between any 2 disk accesses; each typed character is there once unless deleted
- `check_file_sim.sh`: breaks the rules, the order and the saves; the simulation must notice
