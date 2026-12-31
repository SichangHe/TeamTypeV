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

## The session

`teamtypev client --session` ([docs/editor-session.md](../docs/editor-session.md)) keeps what the daemon knows,
unanswered edits, reconnecting and saving without a daemon.
The plugin (`lua/teamtypev.lua`) keeps per buffer the tab, `turn`, `seen` and the `changedtick` last reported.

- a change is reported as the whole text with where the new text ends, once per command (`vim.schedule` after `on_bytes`)
- a patch applies only if nothing is unreported; the buffer keeps its `modified` state, as the daemon writes the file
    - no autocommand fires while it applies, and `applied` is said before cursors move: once the text is in
      the buffer, a failure must not turn it into typing, which the daemon would add again
- a line that others put exactly at a cursor in column 0 goes before it, in every window: Neovim does so itself,
  except for the current window in insert mode, where an extmark does
- a patch that does not apply is asked for again, 5 times, each later than the one before
- a client that ended is started again, and each buffer resumes; more than 3 in a minute end the sharing
- quitting: `close` each tab, then wait for an answer to a last request, so that all of it is in the pipe
    - `discard` only for a modified buffer that the user dropped, not at a signal (`v:dying`)

## Patches that wait

Neovim remembers line numbers during some commands, which a line added or removed above makes wrong, so that
the command changes other text, for everyone. A patch then waits, which the session allows: an operator
waiting for its motion, the command line, `:s///c`, a blockwise insert (the mode is plain `i`, so
`ModeChanged` tells it), a completion menu, and a selection in visual or select mode.

- a patch wholly below the cursor line is applied all the same during completion, and one wholly below both ends
  of a selection while there is one
- a menu that nothing is chosen from, as `'autocomplete'` opens at each word, is ended after 2 s with
  `CTRL-X CTRL-Z`, which keeps the text: else others' text would be hidden for as long as one types
- a report makes the waiting patches stale, and the daemon sends them again
- limit: in insert mode, `CTRL-U` and `CTRL-W` stop where the insert began, by a line number that cannot be
  moved. After others add a line above, they may delete past it, on the line one types in; `u` restores it

## Buffers that are not shared

- shared only from `opened` on; until then, and after `stopped`, an ordinary file that Neovim writes
    - saved before `opened`: close and open again, or the daemon would take the `open` for the older text
    - reloaded before `opened`: the same
- `stopped`: `:w` writes it, asking first if the file holds neither the buffer's text, nor the last one known to be
  there, nor one that the daemon may still have had to write, then tries to share it again
    - those are the last 3 that the client was given, or the newest alone if the file held it when sharing stopped
    - a rare needless question is better than overwriting what somebody put there, as by removing a line
    - it does not share it first, for the daemon to merge: `:w` is done when it returns, sharing is not
    - a client that gave up leaves a journal: the next save removes it, as the file then has its text
- not shared: an encoding other than UTF-8, `mac` line ends

## Writing and renaming

- `:w` of a shared buffer asks the session to save: the daemon, or without one the client, writes the file
  ([who writes](../docs/editor-session.md#who-writes-a-shared-file))
    - `modified` stays set until then, as in any buffer
    - a save that fails leaves the buffer `modified`, so `:wq` does not quit; Ctrl-C ends the wait
    - `:w!` and `:wq!` write the file past the session and share the buffer anew
- another path is written as Neovim would
- `:saveas` and `:file` close the old file, then open the new name

## Line ends

- the daemon's lines end at `\n` only, so a CR belongs to its line
- a `dos` buffer keeps CRLF out of its lines: the plugin adds the CRs to what it sends and takes them out of what it applies
    - remote text with a bare LF turns the buffer `unix`, with visible CRs, rather than differ from the daemon
- the byte order mark of a `bomb` buffer is part of the shared text
- a `:set` of `fileformat`, `endofline` or `bomb` is sent at once

## Undo takes back others' text

`u` also takes back what others typed since the text it returns to, and that is then shared.
Neovim offers no way to change its undo history: `undolevels=-1` drops all of it, `undojoin` joins others' text to
the user's own. A second undo system is not worth its faults.

## Limits

- Neovim does not tell a plugin of the `!` of `:wa!`, `:wqa!` and `:xa!`: with a hung daemon, `:w!` each buffer
- after `kill -9`, recovering from the swap file and writing puts back old text over what others wrote since
- a shared file has no undo file and no backup
- `:w ++ff=dos` writes a shared buffer with its own line ends

## Deployment

The plugin ships in this repository's `nvim-plugin` directory. TeamTypeV does not publish changes to upstream Teamtype's plugin repository.
