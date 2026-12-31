<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# TeamTypeV for VS Code
(authored by agents unless marked 🧑)

Install the [TeamTypeV executable](../README.md#installation) and this extension. VS Code 1.89 or newer is required.

## Install

Install the executable and extension together:

```bash
curl -fsSL https://raw.githubusercontent.com/SichangHe/TeamTypeV/main/install.sh | sh -s -- --editor code
```

For VSCodium, use `--editor codium`. The editor's `code` or `codium` shell command must be available. Restart the editor after installation.

To install a downloaded `teamtypev.vsix` manually, run **Extensions: Install from VSIX...** from the Command Palette and select the file, or run `code --install-extension teamtypev.vsix`. For VSCodium, use `codium` instead of `code`.

To build a package from this checkout, run these commands in `vscode-plugin` (requires Node.js and npm):

```bash
npm ci
npx --yes @vscode/vsce package --out teamtypev.vsix
code --install-extension teamtypev.vsix
```

For extension development, use the [development setup](DEVELOPMENT.md#how-to-run-locally). The upstream marketplace extension does not contain TeamTypeV's changes.

The extension ID is `SichangHe.teamtypev`. It uses separate `teamtypev.*` settings and commands and detects `.teamtypev` directories, so upstream TeamType can remain installed.

## Start editing

Open the folder in VS Code (**File > Open Folder**), then start TeamTypeV from the Command Palette (F1):

- **TeamTypeV: Share This Folder** runs `teamtypev share` in a terminal panel. Send the join code it prints to the other person.
- **TeamTypeV: Join a Shared Folder…** asks for the join code and runs `teamtypev join CODE`. Open an empty folder first. To continue later, open the same folder and leave the code empty.

Answer the questions TeamTypeV asks in the terminal panel, and keep the panel open: closing it stops TeamTypeV. Running [`teamtypev share` or `teamtypev join CODE`](../README.md#share-or-join) yourself in any terminal works the same.

Then open a text file. The extension replaces the ordinary tab with a shared tab, and what you type appears in the other editors without saving. The status bar shows **TeamTypeV** while files are connected; click it to list other people's cursors.

## Saving and closing

TeamTypeV writes the file for you; Save only makes it do so now, also while TeamTypeV is not running. A shared tab keeps the dot for unsaved changes, and VS Code asks when you close it. Either answer is safe: **Don't Save** takes nobody's text back. (The extension does not save by itself, because saving can trim or format text that people are still typing.)

## Undo

**Ctrl+Z (Cmd+Z on a Mac) takes back only your own changes**, and Ctrl+Y, Ctrl+Shift+Z or Cmd+Shift+Z makes them again. **TeamTypeV: Undo My Last Change** in the Command Palette does the same. The last 1000 steps are kept, until you reopen the file, reload the window or change the language mode.

**Undo in the Edit menu, your own key for `undo`, and `u` in Vim extensions still run VS Code's own undo, which can take back what someone else typed**, for everyone. VS Code gives extensions no way to change that. If it happens, press Ctrl+Z to put their text back. To use another key, bind it to `teamtypev.undo` or `teamtypev.redo`.

## When something goes wrong

- **The file was already open** before TeamTypeV started: close it and open it again.
- **The status bar says "TeamTypeV: not running":** click it to start TeamTypeV again. The shared tabs reconnect by themselves, and what you and others typed meanwhile is merged.
- **A save fails as the TeamTypeV daemon does not answer:** what you typed is kept; save again later, or restart TeamTypeV.
- **A tab "now shows the shared text" and names a copy:** the tab had text of yours that could not be merged safely, mostly what was typed while TeamTypeV, VS Code or its extensions were restarting. Copy what is missing from the file that the message opens, in `.teamtypev/trash`.
- **You are asked to close the tab and reopen the file:** TeamTypeV could not share it again by itself.
- **There are no TeamTypeV commands in the Command Palette:** the folder may be in Restricted Mode. Run **Workspaces: Manage Workspace Trust** and trust it, if you do.
- **The extension could not run the program:** it looks in your `PATH` and then in `~/.local/bin`. For another place, set `cmd` below to the full path followed by `"client"`.
- **SSH, WSL and container windows:** install both the extension and the program there, where the shared directory is.

## Configuration

You rarely need this. To run another program or recognize other directories, change the default in your `settings.json` (*F1 -> Preferences: Open User Settings (JSON)*) and reload the window:

```jsonc
"teamtypev.configs": {
  "teamtypev": {
    "cmd": [ "teamtypev", "client" ],
    "rootMarkers": [ ".teamtypev" ]
  }
}
```

Available options:

- `cmd`: the command that connects the editor to TeamTypeV, as a list of words
- `rootMarkers`: names that mark a directory as shared
