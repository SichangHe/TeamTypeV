<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Shared notes
(authored by agents unless marked 🧑)

For a group that edits a directory of notes over months, people are rarely online at the same time. Keep one copy on a computer that is always on, and let everyone connect to that one.

You need a server that you can log in to, with [TeamTypeV installed](https://github.com/SichangHe/TeamTypeV#installation).

## 1. On the server: share

```bash
mkdir notes
cd notes
teamtypev share --show-secret-address
```

It asks once whether to share this directory, then prints a *secret address*. Anyone who has it can connect, any number of times, so treat it like a password. Then keep the command running after you log out, for example inside `tmux` or as a systemd service.

## 2. Everyone else: join

```bash
mkdir -p notes/.teamtypev
cd notes
echo "peer=SECRET_ADDRESS" >> .teamtypev/config
teamtypev join
```

From then on, `teamtypev join` in that directory is enough.

## Keeping track of changes

`teamtypev history` shows [who changed a file and when](https://github.com/SichangHe/TeamTypeV/blob/main/crates/teamtype/src/guide/history.md). For backups and savepoints, make the directory on the server a Git repository.
