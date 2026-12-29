# Getting started
(authored by agents unless marked 🧑)

TeamTypeV lets several people edit the files of one directory at the same time, each on their own computer and in their own editor (VS Code, Neovim or Emacs). One person shares a directory; the others join it. Everyone then has the files on their own disk, and what one person types shows up for the others as they type.

## 1. Everyone: install

Install TeamTypeV and the plugin for your editor as described at https://github.com/SichangHe/TeamTypeV#installation, then restart your editor. It runs on Linux and macOS; on Windows, install and use it inside WSL. Everyone should install the same build. To check, run `teamtypev --version` in a terminal.

## 2. One person: share

In a terminal, go to the directory you want to share, and run the command below. The directory must be on a local disk: most network folders (NFS) are refused.

```
teamtypev share
```

The first time, it asks whether to share this directory. Then it prints a join code such as `5-paragraph-bedlamp`. Send the code to the other person, for example in a chat message. Leave the command running.

## 3. Everyone else: join

In a terminal, make an empty directory, go into it, and run `teamtypev join` with the code:

```
mkdir shared-project
cd shared-project
teamtypev join 5-paragraph-bedlamp
```

The sharer's files appear in the directory. Leave the command running.

A code works for one person, once. The sharer's terminal prints a new code after each join; send that one to the next person.

Use an empty directory if you can. In a directory that has files, TeamTypeV asks first. Then the sharer's files win: a file of yours that differs from the sharer's file of the same name is kept next to it as `NAME.conflict-…`, and your other files are sent to everyone.

In VS Code, steps 2 and 3 work without a separate terminal: open the folder, press F1, and run `TeamTypeV: Share This Folder` or `TeamTypeV: Join a Shared Folder…`. They run the same commands in a panel inside VS Code, where you answer the same questions.

## 4. Everyone: edit

Open a file from your own copy of the directory in your editor. The plugin connects by itself; there is nothing to click. Type: the others see your text, and your cursor with your name, without anyone saving. The name is that of your Git configuration; choose another with `--username NAME` after `share` or `join`. People can use different editors. To try it alone, share one directory and join from another on the same machine. Keep backups of important work.

In Neovim, undo (`u`) can take back someone else's latest edit. That undo reaches everyone. To reverse just your own change, edit the affected text directly. If you accidentally undo a collaborator's change, redo it at once with Ctrl-R. In Emacs, and in VS Code with Ctrl+Z (Cmd+Z on a Mac), undo takes back only your own edits; Undo in VS Code's Edit menu and `u` in its Vim extensions can still take back those of others.

If nothing shows up for the others:

- A file that was open before `teamtypev share` or `join` started is not connected. Close and reopen it.
- The editor must be able to find the `teamtypev` program. The installer says how; for VS Code, the plugin also looks in `~/.local/bin`, where the installer puts it.
- The terminal running `teamtypev share` or `join` prints a line when the other person connects, and an `Editor ... connected` line when your editor does. It also says when the connection is lost.

## Stopping and continuing

Press Ctrl+C in the terminal to stop. Your files stay where they are. To continue later, the sharer runs `teamtypev share` again, and the others run `teamtypev join`, without a code, in the same directories as before.

## More help

```
teamtypev guide            list the help pages
teamtypev guide files      a file or image does not show up for the other person
teamtypev guide slow       joining or syncing feels slow
teamtypev guide history    get an earlier version of a file back
teamtypev guide git        use Git from a joined directory
teamtypev help share       every option of a command
```
