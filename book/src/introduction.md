<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Introduction
(authored by agents unless marked 🧑)

TeamTypeV lets several people edit the files of one directory at the same time, each on their own computer and in their own editor.

Five chapters are the help pages that `teamtypev guide` prints. Their text is kept with the program, so when you read these files on GitHub instead of in the built book, open them there: [start](../../crates/teamtype/src/guide/start.md) (Getting started), [files](../../crates/teamtype/src/guide/files.md) (Ignored files and images), [slow](../../crates/teamtype/src/guide/slow.md) (When something feels slow), [history](../../crates/teamtype/src/guide/history.md) (Earlier versions and Git users), and [git](../../crates/teamtype/src/guide/git.md) (Working with Git).

The main part of this documentation is aimed at users:

- [Getting started](getting-started.md) shows you how to install TeamTypeV, and how to make your first steps in it.
- [Concepts](concepts.md) goes into the fundamentals of how TeamTypeV operates, which is important for using it effectively.
- [Features](features.md) explains various things you can do with it (and some things you can't do yet).
- [TeamTypeV in practice](in-practice.md) contains detailed advice for how to use TeamTypeV for certain workflows.
- [Related projects](related-projects.md) lists other software which have attempted to build similar systems.

There is also a section aimed at people who want to help improving TeamTypeV:

- [Writing new editor plugins](editor-plugin-dev-guide.md) specifies the protocol we use for communicating between the daemon and editors, and lists other things a plugin needs to do.
- [What to learn from us](learn-from-us.md) might be interesting to you if you want to build new software like this, especially if you find this after TeamTypeV has died. 💀
