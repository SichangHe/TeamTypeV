<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# TeamTypeV
(authored by agents unless marked 🧑)

TeamTypeV lets several people edit the files of one directory at the same time, each on their own computer and in their own [editor](#editor-plugins). What one person types shows up for the others as they type. The files stay ordinary local files, the computers connect peer to peer, and Git commands are forwarded to the person sharing the directory.

```bash
teamtypev share                      # in the directory to share; prints a join code
teamtypev join 5-paragraph-bedlamp   # the other person, in an empty directory
```

Then both open files from their directory in their editor. After [installing](#installation), `teamtypev guide start` walks through a first session, and `teamtypev --help` lists everything else.

TeamTypeV is independently maintained and derived from [Teamtype](https://github.com/teamtype/teamtype), previously called Ethersync. The original authors built the peer-to-peer collaboration engine, editor protocol, and plugins on which this project depends. Please report TeamTypeV problems [here](https://github.com/SichangHe/TeamTypeV/issues), rather than to the upstream maintainers.

TeamTypeV uses the `teamtypev` command, `.teamtypev` state directory, `.teamtypevignore` files, and its own editor plugins. Upstream Teamtype can remain installed with its separate names. Install TeamTypeV from this repository; packages named `teamtype` in public package managers belong to upstream.

## Installation

Install the latest nightly build into `~/.local/bin` on Linux or macOS. In a terminal, the installer also asks which editor to set up:

```bash
curl -fsSL https://raw.githubusercontent.com/SichangHe/TeamTypeV/main/install.sh | sh
```

To choose directly, replace `sh` with `sh -s -- --editor emacs`, `sh -s -- --editor code` (VS Code), `sh -s -- --editor codium`, or `sh -s -- --editor nvim`. Select several with repeated options, such as `sh -s -- --editor emacs --editor code`, or enter space-separated choices in the menu. Use `sh -s -- --no-editor` to install only the executable.

**Do not use the Emacs plugin of the current build (Nightly of Dec 23, 2026): it loses text.** It never shows what others type, and saving in Emacs then deletes that for everyone. The installer refuses it. Use the plugin in this repository instead: see [Emacs](emacs-plugin/README.md#install).

Add `--dir DIR` to install elsewhere, or `--release TAG` for another release, after `sh -s --`. For the default location, run this in each terminal used for TeamTypeV or launching your editor:

```bash
export PATH="$HOME/.local/bin:$PATH"
```

Add that line to your shell's startup configuration to keep it for future terminals. Restart your editor. The VS Code extension also finds the executable in `~/.local/bin` by itself; for another location, launch VS Code with `code .` from a terminal with this PATH.

To build from source, clone this repository, check out `main`, and run `cargo build --locked --release`. The executable is `target/release/teamtypev`.

## Share or join

For a first session, follow the [getting-started guide](crates/teamtype/src/guide/start.md), which `teamtypev guide start` also prints.

In the directory to share:

```bash
teamtypev share
```

It prints a join code. Each code works for one person, once; a new one appears after each join. In an empty directory, the other person joins with the code:

```bash
teamtypev join CODE
```

Join from an empty directory if you can. In a directory that has files, TeamTypeV asks first. Then the sharer's files win: a file of yours that differs from the sharer's file of the same name is kept next to it as `NAME.conflict-…`, and your other files are sent to everyone. Keep backups of important work.

Leave both commands running while editing; they run the collaboration daemons used by the editor plugins. Stop them with Ctrl+C. To continue later, run `teamtypev share` again, and `teamtypev join` without a code. In VS Code, the commands **TeamTypeV: Share This Folder** and **TeamTypeV: Join a Shared Folder…** run them for you.

## Editor plugins

Use the TeamTypeV plugin for your editor. Upstream marketplace plugins may lack TeamTypeV's editor changes.

- [Neovim](nvim-plugin/README.md)
- [VS Code/Codium](vscode-plugin/README.md)
- [Emacs](emacs-plugin/README.md)
- [Obsidian](https://github.com/SichangHe/teamtypev-obsidian) (experimental, installed separately)

## Git in a shared directory

The sharer keeps the Git repository. Joiners run `teamtypev git status`, `teamtypev git add FILE`, and `teamtypev git commit -m "MESSAGE"`; commands wait for their preceding edits and execute on the sharer. Checkout and other file changes synchronize to everyone. Joiners need no `.git`.

For ordinary `git`, run `source .teamtypev/activate` in bash or zsh, or `source .teamtypev/activate.fish` in fish, before starting your editor. Run `deactivate` to restore your PATH. Terminal commands support interactive editors, `add -p`, pagers, and colors using the sharer's programs and configuration. Tools that read `.git` directly still need a local repository. Both VCS synchronization flags are deprecated no-ops. See [Git setup and limits](book/src/git-integration-synchronized.md), including automatic activation with direnv.

## Documentation and checks

`teamtypev --help` groups the commands, and `teamtypev guide` lists help pages that the program carries with it:

- [start](crates/teamtype/src/guide/start.md): a first session
- [files](crates/teamtype/src/guide/files.md): a file or image does not show up for the other person
- [slow](crates/teamtype/src/guide/slow.md): joining or syncing feels slow
- [history](crates/teamtype/src/guide/history.md): get an earlier version of a file back; commit under your own name
- [git](crates/teamtype/src/guide/git.md): use Git from a joined directory

Read the [user documentation](book/src/introduction.md), [editor protocol](book/src/editor-plugin-dev-guide.md), and [contributing guide](CONTRIBUTING.md).

The repository contains [automated feature checks](verification/feature-tests.md) and tests against real daemons and editors. The name TeamTypeV does not imply that the whole system is formally verified; tests establish only the behaviors they exercise.

## Upstream credit

Credit belongs to [Teamtype's contributors](https://github.com/teamtype/teamtype/graphs/contributors), including Moritz Neeb (zormit), blinry, and Caleb Maclennan. Copyright notices, license files, Git history, and the [upstream changelog](CHANGELOG.md) preserve their contributions. Historical design records describe upstream decisions under the original name.

Upstream Teamtype received funding from [NLnet's NGI0 Core Fund](https://nlnet.nl/core/) in 2024 and the [Prototype Fund](https://www.prototypefund.de/) and [Federal Ministry of Research, Technology and Space](https://www.bmbf.de/EN/) in 2025. These acknowledgments describe upstream funding, not funding awarded to TeamTypeV.

Teamtype's [documentation](https://teamtype.github.io/teamtype/), [FOSDEM 2025 talk](https://fosdem.org/2025/schedule/event/fosdem-2025-4890-ethersync-real-time-collaboration-in-your-text-editor-/), and [community](https://teamtype.zulipchat.com) explain the original project. The implementation builds on [Automerge](https://automerge.org), [Iroh](https://www.iroh.computer), and [Magic Wormhole](https://magic-wormhole.readthedocs.io).

## License

The program is licensed under the GNU Affero General Public License, version 3 or later. Individual files retain their copyright and license notices; see [LICENSE.md](LICENSE.md) and [LICENSES](LICENSES/).
