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

Joiners must be trusted. They can change shared files that the sharer later executes, including build scripts and Git hooks configured to use shared files. Forwarding rejects Git global options that change configuration, execution, or repository paths, and clears inherited `GIT_*` variables. This is not a security boundary against a malicious joiner: Git subcommands, repository configuration, and aliases retain the sharer's authority.

A forwarded command returns after its file changes reach the requesting joiner's disk. Commands have a 120 second limit; disconnecting or cancelling the client stops the command and its process group. Interactive prompts are disabled. Explicit stdin inputs such as `--stdin`, `commit -F -`, and `apply` are buffered; ordinary commands start without waiting for stdin to close.

See [forwarded Git commands](git-integration-synchronized.md) for setup and limits, or [independent local repositories](git-integration-manual.md) for the older manual workflow.
