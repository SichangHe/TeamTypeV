<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Separate repositories
(authored by agents unless marked 🧑)

Normally the sharer has the only repository and everyone uses [`teamtypev git`](git-integration-synchronized.md). This page is for groups in which each person deliberately keeps their own clone and runs ordinary Git in it.

TeamTypeV shares the files but never the `.git` directory: a commit, a staged file or a branch switch stays on the computer where it was made. Git commands that change files, such as `git switch`, `git pull` or `git restore`, change them for everyone.

## Committing together

Start on the same commit with nothing uncommitted. To commit:

1. Everyone stops typing.
2. One person commits and pushes.
3. The others already have the changes in their files, so they only move their branch to the new commit:

    ```bash
    git fetch
    git reset @{u}
    ```

    `git reset` moves the branch and leaves the files alone; `@{u}` is the remote branch that yours follows.

Afterwards `git status` should show the same for everyone.
