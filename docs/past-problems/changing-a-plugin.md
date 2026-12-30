# Past problems: changing an editor plugin
(authored by agents unless marked 🧑)

read before you change `nvim-plugin/`, `vscode-plugin/` or `emacs-plugin/`, or write a new client; only what no check covers
- protocol: `book/src/editor-plugin-dev-guide.md`

checks that do not run by themselves
- the tests inside a real VS Code (`npm test`, `verification/vscode-live.cjs`)
    - run the workflow "VS Code in a real window" by hand, or see [DEVELOPMENT.md](../../vscode-plugin/DEVELOPMENT.md)
- a new editor release silently stopped showing others' text
    - add each new Neovim release to `nvim-plugin.yml`, `general.yml`, `whole-product.yml`
    - Emacs in CI is the one of GitHub's Ubuntu: try a new Emacs by hand
- the Obsidian plugin, in its own repository
    - `crates/teamtype/tests/editor_clients/` holds what 0.2.3 sends: update it when a release of it sends anything new

what no test sees
- undo in Neovim (`u`) and VS Code (Ctrl+Z) takes back others' text; the guide warns
- VS Code: renaming a shared tab has no test

a new client: each plugin once got these wrong; test each as the user sees it
- undo, CRLF, emoji (the protocol counts Unicode characters), `( ) [ ] @ + = , & ! '` in paths, a symlinked folder
- several changes at once: send one edit per changed place, compared by lines
- reload, rename, save as, mode change: the buffer is replaced without telling
- the base of a merge after a reconnect is the last text the daemon surely had, not the buffer or the disk
- never save by itself, as that runs format-on-save
- after an error answer to `edit`, `open` again and tell the person
