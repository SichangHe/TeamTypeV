# Past problems: changing an editor plugin
(authored by agents unless marked 🧑)

read before you change `nvim-plugin/`, `vscode-plugin/` or `emacs-plugin/`, or write a new client; each: what one saw, why, what to do
- protocol: `book/src/editor-plugin-dev-guide.md`; Obsidian: its own repository

checks that mislead
- a change that only a real VS Code shows
    - `npm test` and `verification/vscode-live.cjs` run in no workflow: run them by hand, see [DEVELOPMENT.md](../../vscode-plugin/DEVELOPMENT.md)
- a new editor release silently stopped showing others' text
    - Neovim 0.13 with the older plugin; Emacs 31 also changed what it wants of each file
    - add each new editor release to the CI matrix and type from both sides in it (`2d8edeba`, `04a7bfe1`)

what every plugin got wrong at least once: check all of them after fixing one
- others' text was undone or doubled by undo
    - remote edits entered the own undo history (`5595d5d4`, `7a2933b4`, `b83f1fe3`)
- what others typed vanished after a reconnect or a reload
    - the base of the merge was the buffer, or the disk
    - the base is the last text the daemon surely had: answered edits and received edits (`61979486`, `deb951bb`)
- others' lines cut or gone after a formatter, several cursors or typing during `open`
    - one replacement from the first to the last change
    - send one edit per changed place, compared by lines (`d0fb2c7d`, `157ab9fd`, `bfca1c72`)
- every CR of a shared file removed, or lines typed into wrong places
    - CRLF was changed by a save, by the editor's line-end mode, or a position fell between CR and LF (`2748507d`, `83f673b1`)
- the tab and the daemon disagreed after emoji
    - UTF-16 units, or half a surrogate pair; the daemon counts Unicode characters (`d572c8bf`, `233136b1`)
- a buffer looked shared, and neither sent nor received
    - the editor replaced it without telling: reload, reopened tab, language or major mode change, save as, rename (`deb951bb`, `2e65a40e`, `bd40794b`)
    - in Emacs also: a hook added only to the buffer that was current at load (`28725110`)
- remote edits never arrived for some paths
    - `( ) [ ] @ + = , & ! '` are percent-encoded differently, and a symlinked folder has 2 names; compare one normal form (`9f69c6d3`)
- whitespace vanished while typing, others' half-typed code got reformatted
    - the plugin saved after each change, which runs format-on-save; never save by itself (`2611fdce`)
- a tab was dropped as "refused" when the daemon merely stopped
    - `vscode-jsonrpc` reports a failed write as a `ResponseError`, like the daemon's own errors (`7f14370c`)
- an edit looked accepted, then the tab stopped syncing
    - after any error answer to `edit` the daemon has forgotten the file: open it again, and tell the person (`3281e3e4`, `d0fb2c7d`, `55e30a92`)
