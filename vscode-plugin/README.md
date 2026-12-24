<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# VS Code plugin for 🍃 [TeamTypeV](https://github.com/SichangHe/TeamTypeV)-compatible projects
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
- **TeamTypeV: Join a Shared Folder…** asks for the join code and runs `teamtypev join CODE`. Open an empty folder first.

Answer the questions TeamTypeV asks in the terminal panel, and keep the panel open: closing it stops TeamTypeV. Running [`teamtypev share` or `teamtypev join CODE`](../README.md#share-or-join) yourself in any terminal works the same.

Then open a text file. The extension finds `.teamtypev` and connects automatically. It replaces the ordinary file tab with a shared tab; edit there. Edits appear in other connected editors without saving, the daemon writes them to the file, and Save asks it to do so now. The plugin never saves by itself, since that would trim whitespace or format text that people are still typing, so a shared tab keeps the unsaved dot and VS Code asks when you close it: either answer is safe, and **Don't Save** takes nobody's text back. The status bar shows **TeamTypeV** while files are connected; click it to list other people's cursors. It shows **TeamTypeV: not running** when the daemon stopped; click it to start the daemon again.

**Undo (Ctrl+Z, or Cmd+Z on a Mac) takes back only your own changes in a shared tab**, and redo (Ctrl+Y, Ctrl+Shift+Z, or Cmd+Shift+Z) makes them again. This history starts empty when you share or reopen a file, reload the window, or change the language mode, and holds the last 1000 steps.

This works only for these keys and for **TeamTypeV: Undo My Last Change** in the Command Palette. **Undo in the Edit menu, a key you bound to `undo` yourself, and `u` in Vim extensions still run VS Code's own undo, which can take back what someone else typed**, for everyone. VS Code gives extensions no way to change that. If it happens, press Ctrl+Z: that puts their text back. To bind another key, use the commands `teamtypev.undo` and `teamtypev.redo`.

If the Command Palette shows no TeamTypeV commands, the folder may be in Restricted Mode: run **Workspaces: Manage Workspace Trust** and trust it, if you do.

If the file was already open before starting the daemon, close it and reopen it. If the daemon stops while files are connected, the status bar says so; start the daemon again and the shared tabs reconnect by themselves, a few seconds later (30 at most), without reloading the window, and the status bar item returns. What you typed in a tab meanwhile is kept and shared, and the changes others made meanwhile arrive. (If the daemon dies right after applying an edit of yours and before answering it, that edit's text can appear twice.) If the daemon refuses an edit or no longer has a shared file, the tab is shared again by itself from what the daemon had, and your text is sent again; only if that fails too you are asked to close the tab and reopen the file. Reload the window after changing extension settings.

The extension runs the `teamtypev` found in your `PATH`, or else `~/.local/bin/teamtypev`, where the installer puts it. If the extension reports that it could not run the program, set `cmd` below to the full executable path followed by `"client"`. In SSH, WSL, or container windows, install both the extension and executable in that remote environment, where the shared directory and daemon run.

## Configuration

A configuration for connecting to TeamTypeV daemons is provided as a default value.

You can also use this plugin with other collaboration servers.

To add other configurations, add a section like this to your `settings.json` (you can access it using *F1 -> Preferences: Open User Settings (JSON)*):

```jsonc
"teamtypev.configs": {
  /* Default configuration */
  "teamtypev": {
    "cmd": [ "teamtypev", "client" ],
    "rootMarkers": [ ".teamtypev" ]
   },

  /* Hypothetical configuration for another program */
  "http": {
    "cmd": [ "teamtypev-http" ],
    "rootMarkers": [ ".teamtypev-http" ]
  },
}
```

Available options:

- `cmd`: Array of strings to specify the command to be launched to connect to the collaboration server.
- `rootMarkers`: Array of strings to indicate if a directory should be considered as a collaboration project for this configuration.
