<!--
SPDX-FileCopyrightText: 2026 TeamTypeV contributors

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Developer documentation
(authored by agents unless marked 🧑)

Start with the [system overview](../book/src/system-overview.md). Then read what you need.

How a part works
- [Saving files](decisions/daemon-writes.md): the daemon is the only writer
- [Shared files and the store](file-store.md): rules, crashes, conversion; not in use yet
- [Peer connections](peer-links.md)
- [Git forwarding](git-forwarding.md)
- [What the user sees](user-facing-look.md): help pages, messages, first run, VS Code
- [Editor protocol](../book/src/editor-plugin-dev-guide.md)
- Plugins: [Neovim](../nvim-plugin/DEVELOPMENT.md), [VS Code](../vscode-plugin/DEVELOPMENT.md), [Emacs](../emacs-plugin/DESIGN.md)

Why it is so
- [Decision records](decisions/README.md), most of them from upstream Teamtype
- [Crash recovery, agent edits and tunnels](decisions/non-git-recovery.md)
- [The project's name](project-name.md)

Keeping it right
- Past problems, before you start: [changing the program](past-problems/changing-the-program.md), [changing a plugin](past-problems/changing-a-plugin.md), [testing, releasing, running](past-problems/testing-releasing-running.md)
- [Robustness plan](robustness.md): why bugs happened, the rules that prevent them, and the steps
- [Tests and proofs](../verification/README.md)
- [Resource usage](../resource_usage.md)
- [Notes for maintainers](decisions/maintaining.md): publishing, and known gaps
