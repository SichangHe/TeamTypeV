<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# TeamTypeV
(authored by agents unless marked 🧑)

TeamTypeV lets several people edit the files of one directory at the same time, each on their own computer and in their own editor: VS Code, Neovim or Emacs. What one person types shows up for the others as they type, with everyone's cursors.

- **Your files stay yours.** Everyone has ordinary files on their own disk, and can go on working offline.
- **No account and no server to run.** The computers connect directly where they can, always encrypted.
- **Git works for everyone.** One person has the repository; the others run `teamtypev git` in it from their own computer.
- **Tools and coding agents can join in.** Edits by other programs are merged with what people type, and `teamtypev agent-edit` changes one piece of text without touching the rest.

**Do not run `source .teamtypev/activate` with the build of Dec 24, 2026.** After it, any `git` command starts itself again without end and can fill the computer with processes. Use `teamtypev git ...` instead, which works. To stop it, run `rm .teamtypev/bin/git` in the shared folder. A fixed build is on its way.

It runs on Linux and macOS, and on Windows inside WSL.

## Installation

```bash
curl -fsSL https://raw.githubusercontent.com/SichangHe/TeamTypeV/main/install.sh | sh
```

This puts the latest nightly build in `~/.local/bin`, asks which editor to set up, and says if you must add that directory to your `PATH`. Then restart your editor.

**If you installed before Dec 24, 2026, run the installer again**: the older build can lose text, above all in Emacs. Everyone in a shared session should update.

<details>
<summary>Installer options, and building from source</summary>

Put options after `sh -s --`, for example `sh -s -- --editor code`:

- `--editor nvim|emacs|code|codium`: set up this editor without asking; repeat it for several
- `--no-editor`: install only the program
- `--dir DIR`: install elsewhere
- `--release TAG`: install another release

To build from source, run `cargo build --locked --release` in a clone of this repository. The program is `target/release/teamtypev`. The pages under [Editors](#editors) say how to install a plugin by hand.

</details>

<details>
<summary>Uninstalling</summary>

Stop TeamTypeV, then remove what the installer added:

- the program: `rm ~/.local/bin/teamtypev`
- Neovim: `rm -r ~/.local/share/nvim/site/pack/plugins/start/teamtypev`, and with lazy.nvim `rm ~/.config/nvim/lua/plugins/teamtypev-installer.lua`
- Emacs: `rm -r ~/.local/share/teamtypev`, and the line that loads `teamtypev/emacs/setup.el` at the end of your init file
- VS Code: `code --uninstall-extension SichangHe.teamtypev` (Codium: `codium`)

A shared directory keeps its history and settings in `.teamtypev`. Deleting that leaves your files alone, but the history is gone, and you need a new code to join again.

</details>

## Share or join

One person goes to the directory to share and runs this. It asks whether to share that directory, then prints a join code:

```bash
teamtypev share
```

The other person joins from an empty directory:

```bash
teamtypev join 5-paragraph-bedlamp   # the code works for one person, once
```

A new code is printed after each join, for the next person. Use directories on a local disk: most network folders (NFS) are refused.

Leave both commands running, open a file from your own copy of the directory in your editor, and type. Ctrl+C stops. To continue later, run `teamtypev share` again, and `teamtypev join` without a code.

Only share with people you trust: they can change every shared file, and run Git commands on the sharer's computer. Keep backups of important work.

[Your first session](crates/teamtype/src/guide/start.md) explains each step, and what to do if nothing shows up.

## Editors

- [VS Code/Codium](vscode-plugin/README.md)
- [Neovim](nvim-plugin/README.md)
- [Emacs](emacs-plugin/README.md)
- [Obsidian](https://github.com/SichangHe/teamtypev-obsidian), experimental, installed separately

## Learn more

These pages are also in the program: `teamtypev guide` lists them.

- [A file or image does not show up](crates/teamtype/src/guide/files.md)
- [Joining or syncing feels slow](crates/teamtype/src/guide/slow.md)
- [Get an earlier version of a file back](crates/teamtype/src/guide/history.md)
- [Use Git from a joined directory](crates/teamtype/src/guide/git.md)

The [user documentation](book/src/introduction.md) covers the rest: [how it works](book/src/system-overview.md), [an always-online copy for a group](book/src/shared-notes.md), [settings](book/src/configuration.md), [your own relays](book/src/relays.md) and [known limits](book/src/workarounds.md).

To change TeamTypeV or write a plugin for another editor, start at [CONTRIBUTING.md](CONTRIBUTING.md). Report problems [here](https://github.com/SichangHe/TeamTypeV/issues).

The "V" does not mean that the whole program is formally verified. Some core parts are; [verification](verification/README.md) says which, and what is only tested.

## Upstream credit

TeamTypeV is an independent project derived from [Teamtype](https://github.com/teamtype/teamtype), previously called Ethersync, whose authors built the collaboration engine, the editor protocol and the plugins it depends on. Both can be installed side by side: TeamTypeV has its own command, `.teamtypev` directory, `.teamtypevignore` files and plugins. Packages named `teamtype` in package managers are Teamtype, not this project.

Credit belongs to [Teamtype's contributors](https://github.com/teamtype/teamtype/graphs/contributors), including Moritz Neeb (zormit), blinry, and Caleb Maclennan. Copyright notices, license files, Git history, and the [upstream changelog](CHANGELOG.md) preserve their contributions. Historical design records describe upstream decisions under the original name.

Upstream Teamtype received funding from [NLnet's NGI0 Core Fund](https://nlnet.nl/core/) in 2024 and the [Prototype Fund](https://www.prototypefund.de/) and [Federal Ministry of Research, Technology and Space](https://www.bmbf.de/EN/) in 2025. These acknowledgments describe upstream funding, not funding awarded to TeamTypeV.

Teamtype's [documentation](https://teamtype.github.io/teamtype/), [FOSDEM 2025 talk](https://fosdem.org/2025/schedule/event/fosdem-2025-4890-ethersync-real-time-collaboration-in-your-text-editor-/), and [community](https://teamtype.zulipchat.com) explain the original project. The implementation builds on [Automerge](https://automerge.org), [Iroh](https://www.iroh.computer), and [Magic Wormhole](https://magic-wormhole.readthedocs.io).

## License

The program is licensed under the GNU Affero General Public License, version 3 or later. Individual files retain their copyright and license notices; see [LICENSE.md](LICENSE.md) and [LICENSES](LICENSES/).
