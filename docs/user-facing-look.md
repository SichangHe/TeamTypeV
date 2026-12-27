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
- `teamtypev --help` ends with what each command costs in CPU, memory and disk I/O; measured in `resource_usage.md`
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
- joining from a directory that has files: the sharer's file wins, no text merge
  - a local file that differs is renamed to `<name>.conflict-<id>-<n>` before the shared one is written, and `join` prints it
    - naming as for concurrently created files; the copy and the other local files are shared once the join has everything
  - until the joiner has all the sharer had (peer's heads present, sharer's history id present), no local file is made a shared file
    - why: a file both made would be a concurrent creation, and which one shows would be arbitrary
    - `.teamtypev/joining` exists meanwhile, so a daemon stopped mid-join continues the same way
    - a saved document wo a sharer's history id (none, or unreadable) counts as not joined
  - the shared file is created like in an empty directory, so it does not take over the local file's permission bits; the copy keeps them
  - a copy that cannot be made (rename fails): the two texts are merged as for a file created outside, with a warning
  - not covered: a file opened in an editor before the first sync is shared at once
  - not covered: joining through a peer that is itself mid-join
  - tests: simulation `joining_from_a_directory_with_files_keeps_the_shared_files_and_a_copy_of_each_that_differs`, `joiner_with_an_unreadable_saved_document_joins_again_without_merging`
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
- status bar: `TeamTypeV` when a file connected (again after a reconnect); `TeamTypeV: not running` after the daemon is lost
  - click on the latter restarts in a terminal: `join` if `.teamtypev/joined` exists, else `share`
- a client whose process ended wo open files is dropped, so the next opened file reconnects
  - a client that had open files stays until they close, bc its tabs still hold text
    - the tabs reconnect without a reload once the daemon runs again
      - retries on a timer (1 s, doubling, up to 30 s), at once when the person picks the offer to start it, or opens another file there
      - failed tries show nothing; typing meanwhile is kept and merged with what the daemon has
      - a try that gets no answer within 10 s fails and its process is killed, as is a live one when VS Code shuts the extension down
    - an edit or save the daemon refuses (it forgot the file) opens the tab again on the same connection, once, from the text the daemon had; a second refusal while that is answered says: close the tab and reopen the file
    - opening another file meanwhile first tries to reconnect; if the daemon is not up, it says: start TeamTypeV again, then reopen the file
- one status item for all folders; the latest event wins

tests
- CLI: `crates/teamtype/tests/agent_commands.rs` (questions, refusals), `main.rs` tests (help tree)
- VS Code pure functions: `vscode-plugin/verification/start.cjs` (in CI)
- VS Code in a real window: `vscode-plugin/src/test/start.test.ts` (`xvfb-run npx vscode-test`, local)
- installer: `verification/test_install.py`
