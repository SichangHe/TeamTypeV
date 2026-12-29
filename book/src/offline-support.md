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

The first start after an update can bring the history into a new form. An older TeamTypeV then stops with an error about `.teamtypev/doc`: update it, too. The old history stays as `.teamtypev/doc.before-store` until you stop the new version with Ctrl-C for the first time.
