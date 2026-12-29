# Working with Git
(authored by agents unless marked 🧑)

The sharer owns the Git repository. Joiners need no `.git`, and TeamTypeV never synchronizes version-control directories. From a joined directory, put `teamtypev` in front of the Git command:

```sh
teamtypev git status
teamtypev git diff
teamtypev git add notes.md
teamtypev git commit -m "Update notes"
```

These commands run on the sharer after your preceding edits arrive there. All participants use the same branches and staging area. A checkout, reset, merge, pull, or stash changes the sharer's files, which synchronize to everyone. The sharer should use `teamtypev git` too: ordinary Git bypasses this coordination.

## Typing plain `git`

**Do not run `source .teamtypev/activate` with the build of Dec 24, 2026.** After it, any `git` command starts itself again without end and can fill the computer with processes. Use `teamtypev git ...` instead, which works. To stop it, run `rm .teamtypev/bin/git` in the shared folder. A fixed build is on its way.

Joining creates `.teamtypev/activate`. Run it in a terminal before starting an editor or another tool that runs Git, and `git` in that terminal means `teamtypev git`:

```sh
source .teamtypev/activate       # bash or zsh; in fish: source .teamtypev/activate.fish
git status
deactivate                       # back to ordinary Git
```

## Whose name is on a commit

By default every commit carries the sharer's name. The sharer can let guests commit under their own with `teamtypev share --allow-git-identity 'Name <email>'`; see `teamtypev guide history`.

## Trust

Joiners must be trusted. They can change shared files that the sharer later executes, including build scripts and Git hooks configured to use shared files. Forwarding rejects Git global options that change configuration, execution, or repository paths, and clears inherited `GIT_*` variables. This is not a security boundary against a malicious joiner: Git subcommands, repository configuration, and aliases retain the sharer's authority.

## When a command waits or fails

A forwarded command returns after its file changes reach the requesting joiner's disk, or warns if synchronization takes more than ten seconds. Waiting clients see which command is ahead of them. Commands have no execution deadline; an output send blocked for three minutes cancels them. Disconnecting or cancelling the client sends SIGTERM to the process group, followed by SIGKILL after two seconds. When stdin and stdout are terminals, editors, pagers, and prompts work through a pseudo-terminal on the sharer. Nonterminal stdin streams to Git as it arrives until EOF, using temporary files with no total size limit. Commands that do not read stdin can finish while the input pipe remains open.

If `teamtypev share` or `join` is not running, or the sharer is unreachable, the command says so and runs nothing.
