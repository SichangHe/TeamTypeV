<!--
SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# TeamTypeV Emacs plugin
(authored by agents unless marked 🧑)

## Install

Install the executable and Emacs plugin together:

```bash
curl -fsSL https://raw.githubusercontent.com/SichangHe/TeamTypeV/main/install.sh | sh -s -- --editor emacs
```

**If you installed before Dec 24, 2026, run this again and restart Emacs.** The older plugin never shows what others type, and saving in Emacs then deletes that for everyone.

The installer adds a loader to your Emacs init file, configures Emacs to find the executable, and prints the init file's location. Restart Emacs.

For a checkout-based installation instead, install the [TeamTypeV executable](../README.md#installation), then add this to your init file, replacing the checkout path:

```emacs-lisp
(add-to-list 'load-path "~/path/to/teamtypev/emacs-plugin")
(require 'teamtypev)
```

Restart Emacs, or evaluate those two forms. For a one-time trial, run `emacs -Q -L emacs-plugin -l teamtypev` from the repository root instead.

Check `M-: (executable-find "teamtypev")`. It must return the installed executable. With manual setup, if a desktop-launched Emacs cannot find it, add the installation directory to `exec-path` in your init file; for the default installer location:

```emacs-lisp
(add-to-list 'exec-path (expand-file-name "~/.local/bin"))
```

## Start editing

Run [`teamtypev share` or `teamtypev join CODE`](../README.md#share-or-join) in a terminal and leave it running. In Emacs, use `C-x C-f` to open a UTF-8 text file in that directory. The plugin connects automatically; there is no mode to enable. If the file was already open before loading the plugin or starting the daemon, close its buffer and reopen it.

Look for `TeamTypeV: tracking` followed by the filename in `*Messages*`. Type in the same file from another connected editor to check that edits appear in both without saving. `C-x C-s` asks the daemon to save. If the daemon stops, keep typing and saving: what you type is shared once it runs again. If a save fails, as with a daemon that hangs, Emacs asks whether to write the file anyway; after yes, text that the daemon had already received may appear twice. A file that the daemon ignores or refuses is an ordinary Emacs file.

## Automated test

To test against live daemons and people typing in Neovim at the same time, from the repository root (see [what it needs](../verification/live/whole_product.md)):

```bash
python3 verification/live/whole_product.py target/debug/teamtypev --part editors
```

`TEAMTYPEV_EMACS_BINARY` names an Emacs that is not on the PATH.

See [implementation design](DESIGN.md) for connection and synchronization behavior.
