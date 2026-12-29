<!--
SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Development of the TeamTypeV plugin for Neovim
(authored by agents unless marked 🧑)

Before a change, read [what every plugin got wrong at least once](../docs/past-problems/changing-a-plugin.md).

## Installing a local version

Plugin managers usually have a way to install a plugin from a local directory.
For example, this is a suitable configuration block for Lazy:

```lua
    return {
        dir = os.getenv("HOME") .. "/path/to/teamtypev/nvim-plugin",
        keys = { { "<leader>j", "<cmd>TeamtypevJumpToCursor<cr>" } },
        lazy = false,
    }
```

## Offline edits

- peer loss leaves the editor connected to the local daemon
- local daemon loss keeps tracked buffers editable
    - keep each buffer open until sync finishes
    - retain the last text that the daemon confirmed and all edits since then in memory
    - retry the local connection after 1 s, doubling up to 15 s
    - reopen from the confirmed text
        - replay each edit at daemon revision 0
        - the daemon transforms concurrent edits against the replay
    - a daemon killed after it saved an edit and before its answer got out has the edit twice afterwards

## Files waiting for a daemon

- every opened file is shared once a daemon answers, whatever happened before
    - opened while no daemon runs, or during an outage
    - or the daemon was killed before it answered `open`: nothing typed until then was sent
- until then it is an ordinary file: Neovim writes it and reloads it
- keep the text last read or saved, open with that, then send the difference to the buffer
- a daemon that refuses the file ends this: the error is shown

## Rejected edits

- a remote edit that cannot be applied is answered with an empty edit, and the daemon sends it again
    - `nomodifiable` buffers are made modifiable while applying
    - the third failure in a row ends the sharing of the buffer
- an `edit` the daemon answers with an error means it forgot the file
    - reopen from the last acknowledged or received text and replay the difference, as after a lost daemon
    - a second error before any acknowledgement ends the sharing
- ending the sharing keeps the text and leaves `:w` a no-op, so it cannot overwrite what others typed

## Writing and renaming

- writing a shared buffer to its own path does nothing: the daemon writes that file
    - another path is written as Neovim would
- `:saveas` and `:file` close the old file, then open the new name

## Line ends

- the daemon's lines end at `\n` only, so a CR belongs to its line
- a `dos` buffer keeps CRLF out of its lines: the plugin adds the CRs to what it sends and takes them out of what it applies
    - remote text with a bare LF turns the buffer `unix`, with visible CRs, rather than differ from the daemon
- a `:set` of `fileformat` or `endofline` is sent at once
- `mac` buffers are not handled

## Deployment

The plugin ships in this repository's `nvim-plugin` directory. TeamTypeV does not publish changes to upstream Teamtype's plugin repository.
