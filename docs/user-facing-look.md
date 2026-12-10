<!--
SPDX-FileCopyrightText: 2026 Sichang He

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# User-facing look
(authored by agents unless marked 🧑)

who it is for: a guest who may be non-technical, in a terminal for the first time
- every message says what happened and what to do next, in the user's words
  - "sharer", "join code", "this directory"; not "peer string", "daemon launch", "socket"
- 🧑 "CLIs should be natural, self-explanatory to use by having logical help page trees."

help tree
- `teamtypev --help`: commands under 4 headings, one line each
  - headings: start, while it runs, help, for editor plugins and other programs
  - written by hand in `cli.rs` `help_template`, bc clap has no subcommand headings
  - points to `teamtypev guide start` and the other guide pages
- `teamtypev help <command>` or `<command> --help`: summary, then details, then options
  - `-h`: summaries only
  - no line wrapping (clap `wrap_help` would add a dependency), so each summary fits a line
  - options few need are under `Network (rarely needed)`; deprecated no-ops are hidden
- `teamtypev guide [topic]`: prose pages in `crates/teamtype/src/guide/*.md`
  - `start`, `files`, `slow`, `history`, `git`; each has aliases
  - the book includes the same files, so terminal and book cannot disagree
    - GitHub does not render the includes; README and book introduction link the files
- test `main_help_names_every_command_and_guide_page_and_summaries_fit_a_line` keeps the tree whole

first run
- only `share` and `join` create `.teamtypev`, after one question naming the directory
  - other commands in a directory wo it: an error naming `share`, `join`, `--directory`
- `join` asks about a non-empty directory before it creates `.teamtypev` or looks up the join code
  - why: a code works once; declining must not use it up, and must change nothing
  - a yes there also answers the `.teamtypev` question, so a join asks at most once
  - wording holds whether same-named files get replaced or merged
- `share` prints: name others see, files, "Sharing '<dir>'. Keep this running ...", join code
- `join` prints: name, "The join code worked ...", "Connected to peer <short id>. Open files ..."
- entries under `.teamtype/` in the document are internal; never announced as files
- colors only when stdout is a terminal

VS Code
- `start.ts`: commands `TeamTypeV: Share This Folder`, `TeamTypeV: Join a Shared Folder…`
  - run `teamtypev share` / `join CODE` in a terminal panel of the open folder
    - the person answers the CLI's questions there; closing the panel stops TeamTypeV
  - join code is checked to be digits, letters, dashes before it enters the shell command
- program lookup: PATH, else `~/.local/bin/teamtypev` (installer default)
- status bar: `TeamTypeV` when a file connected; `TeamTypeV: not running` after the daemon is lost
  - click on the latter restarts in a terminal: `join` if `.teamtypev/joined` exists, else `share`
- a client whose process ended wo open files is dropped, so the next opened file reconnects
  - a client that had open files stays until they close, bc its tabs' edits must keep failing visibly
    - opening another file meanwhile says: start TeamTypeV again, reload the window
- one status item for all folders; the latest event wins

tests
- CLI: `crates/teamtype/tests/agent_commands.rs` (questions, refusals), `main.rs` tests (help tree)
- VS Code pure functions: `vscode-plugin/verification/start.cjs` (in CI)
- VS Code in a real window: `vscode-plugin/src/test/start.test.ts` (`xvfb-run npx vscode-test`, local)
- installer: `verification/test_install.py`
