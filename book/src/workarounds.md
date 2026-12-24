<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Common pitfalls and workarounds
(authored by agents unless marked 🧑)

Some things about TeamTypeV are currently still a bit annoying.
Let us show you how to work around them!

## Restarting the daemon requires restarting the editor

A file opened before the daemon (`teamtypev share` or `join`) was started is not connected: close and reopen it once the daemon runs (in Neovim, `:e`).

When the daemon stops while files are connected, the editors say so and stop sharing those files. Start the daemon again, then restart Neovim or reopen the files in Emacs. VS Code reconnects its shared tabs by itself, keeping what you typed meanwhile; no reload is needed.

## Network folders (NFS) are refused

`teamtypev share` and `join` stop with "cannot save files safely" when the file system cannot swap two files in one step, which TeamTypeV needs so that no change to a file is lost while it saves. Use a directory on a local disk.

## Can't work on files from multiple projects in one editor session

The editor plugins currently only connect to a single daemon, when the first file from a shared directory is opened.
To work on files from another project, either use a second editor instance, or close the first one.

## Opening binary files in editors converts them to UTF-8

This happens because most editors are not well-equipped for editing binary data directly; see the [upstream Teamtype discussion](https://github.com/teamtype/teamtype/issues/360).

To edit a binary file together, first convert to a hexdump like this (`-R never` is to disable color output):

    xxd -R never binary_file > binary_file.hex

Then, edit the `.hex` file collaboratively.
Finally, convert back to a binary:

    xxd -r binary_file.hex > binary_file
