<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Saving, and changes by other programs
(authored by agents unless marked 🧑)

## Saving

You do not need to save. The daemon, which is the running `teamtypev share` or `join`, writes everyone's edits to the files as they arrive. Saving in your editor asks it to write the file now. The daemon is the only one that writes a shared file: the editor plugins never do.

## Changes by other programs

The daemon also watches the directory, so changes by other programs reach everyone:

- creating, copying or moving in a file: `touch new_file`, `cp ../elsewhere/file .`
- changing a file: `echo more >> file`, `sort -o file file`, a formatter
- deleting a file: `rm file`

A change to a text file is merged with what people type meanwhile, also when the file is open in an editor. [Ignored files](https://github.com/SichangHe/TeamTypeV/blob/main/crates/teamtype/src/guide/files.md) are left alone.

What to watch out for:

- A program that reads a file, works for a while, and then writes the whole file back undoes what others changed in between. `teamtypev agent-edit` replaces one piece of text instead, and refuses if someone changed that piece; see `teamtypev help agent-edit`.
- A program that keeps a file open for writing can lose what it writes later, because the daemon replaces the file when it saves.
- If you delete a file that is open in an editor on your computer, its text is emptied for everyone, and the file goes away once the editor closes it.
- For Git commands that change files, use [`teamtypev git`](https://github.com/SichangHe/TeamTypeV/blob/main/crates/teamtype/src/guide/git.md), which waits for edits on their way.

If something was lost, look in the [history](https://github.com/SichangHe/TeamTypeV/blob/main/crates/teamtype/src/guide/history.md).
