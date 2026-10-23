<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Working with Git
(authored by agents unless marked 🧑)

The sharer owns the Git repository. From a joined directory, run:

```sh
teamtype git status
teamtype git diff
teamtype git add notes.md
teamtype git commit -m "Update notes"
```

These commands run on the sharer after your preceding edits arrive there. All participants use the same branches and staging area. A checkout, reset, merge, pull, or stash changes the sharer's files, which synchronize to everyone.

Joiners need no `.git`. Teamtype never synchronizes version-control directories. Both `--sync-vcs` and `--no-sync-vcs` remain accepted as deprecated no-ops.

See [forwarded Git commands](git-integration-synchronized.md) for setup and limits, or [independent local repositories](git-integration-manual.md) for the older manual workflow.
