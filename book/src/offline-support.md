<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Working offline
(authored by agents unless marked 🧑)

Everyone has a full copy of the files, so you can go on working without a connection, or after you stop working together. TeamTypeV merges the changes when the computers meet again.

- **While TeamTypeV runs without a connection**, it records your edits as you type and sends them later.
- **While TeamTypeV is not running**, just edit the files. At the next start it compares them with what it had saved, and shares the difference.

## How changes are merged

Everyone ends up with the same files. Edits in different places are all kept. TeamTypeV never stops to ask about a conflict as Git does: when two people change the same sentence, the result combines both, which may need a cleanup, or may not compile.

When two people create a file of the same name, one version is shown and the other is [kept next to it](https://github.com/SichangHe/TeamTypeV/blob/main/crates/teamtype/src/guide/files.md#two-people-created-the-same-file).

## Starting over

TeamTypeV keeps the history of the shared directory in `.teamtypev/doc`. This works because of [CRDTs](https://en.wikipedia.org/wiki/Conflict-free_replicated_data_type) and the [Automerge](https://automerge.org) library.

Two histories cannot be merged. A directory that you shared, or joined from someone else, has one already, so join a different sharer from a new directory. To give your own directory a new history, run `teamtypev share --init`; the old history is lost, and everyone must join again.

The first start after an update can bring the history into a new form. An older TeamTypeV then stops with an error about `.teamtypev/doc`: update it, too.

## Going back to an older TeamTypeV

For 30 days after that first start, the old history stays as `.teamtypev/doc.before-store`. What was written since is in your files, but not in that history.

If nobody else has the directory:

1. Stop TeamTypeV with Ctrl-C, so that the files have everything.
2. In the directory, run `mv .teamtypev/doc .teamtypev/doc.newer && mv .teamtypev/doc.before-store .teamtypev/doc`.
3. Start the older TeamTypeV. It takes the files as they are on the disk, as after any work offline. Then you can delete `.teamtypev/doc.newer`.

If others share it, do not put the old history back: theirs has what was written since, and together the same text would be there twice. Instead:

1. Wait until everyone has the same files, then let everyone stop TeamTypeV with Ctrl-C and install the older version.
2. The sharer runs `teamtypev share --init` with it: a new history from the files as they are. The old one is lost.
3. The others join from a new, empty directory.

## When TeamTypeV does not start

- `Could not read '.../.teamtypev/marker-id'`: this small file says which changes were made on this computer. If TeamTypeV may not read it, or a directory is in its place, it does not start, since it would take your own earlier text for someone else's and could write it twice. Make the file readable again (`chmod u+r .teamtypev/marker-id`). If that is impossible, remove it: TeamTypeV makes a new one, and text that you typed right before the last stop may then be there twice.
