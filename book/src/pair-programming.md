<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Pair programming
(authored by agents unless marked 🧑)

For a short session on an existing project, with two people or more.

1. **Agree on the starting point.** The simplest way is that only one person has the project, shares it, and the others join from empty directories. Someone who joins from their own clone should be on the same commit with nothing uncommitted: where files differ, the sharer's win, and the other version is kept next to it as `NAME.conflict-…`.
2. **Share and join** as in [your first session](https://github.com/SichangHe/TeamTypeV/blob/main/crates/teamtype/src/guide/start.md). Each person needs a new join code.
3. **Commit from any computer** with [`teamtypev git`](https://github.com/SichangHe/TeamTypeV/blob/main/crates/teamtype/src/guide/git.md). It runs in the sharer's repository, so nobody has to pull. If you want everyone to use their own clone, see [separate repositories](git-integration-manual.md).
4. **Stop** with Ctrl+C. Everyone keeps the files. Later, the sharer runs `teamtypev share` again and the others `teamtypev join`; changes made in between [are merged](offline-support.md).
