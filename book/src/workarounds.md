<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Known limits and workarounds
(authored by agents unless marked 🧑)

## After TeamTypeV was started or restarted

A file that was open before `teamtypev share` or `join` started is not connected: close and reopen it (in Neovim, `:e`). Only Neovim, in a folder that was shared before, connects it by itself, within 15 seconds.

If TeamTypeV stops while files are connected, start it again. VS Code and Neovim then reconnect by themselves and keep what you typed meanwhile, so leave those files open. In Emacs, the shared files turn read-only: close and reopen them.

## Network folders (NFS) are refused

`teamtypev share` and `join` stop with "cannot save files safely" when the file system cannot swap two files in one step, which TeamTypeV needs so that no change to a file is lost while it saves. Use a directory on a local disk.

## Binary files cannot be edited together

Binary files are shared, but an editor can only share text in UTF-8.

To edit a binary file together, first convert to a hexdump like this (`-R never` is to disable color output):

    xxd -R never binary_file > binary_file.hex

Then, edit the `.hex` file collaboratively.
Finally, convert back to a binary:

    xxd -r binary_file.hex > binary_file

## Deleting a very large text at once

Deleting 100 KB of text at once keeps each daemon busy for about half a second. Deleting 1.6 MB takes about 8 seconds and, for that time, about 1 GB of memory on the computers that receive the change. Adding text costs little. If you no longer need a very large file, delete the file instead of its text.
