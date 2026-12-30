# Earlier versions, and committing as yourself
(authored by agents unless marked 🧑)

## Getting an earlier version of a file back

TeamTypeV keeps every change anyone made, in `.teamtypev/doc`, along with who made it (the name next to your cursor) and when. A tool or a person that empties or ruins a shared file therefore does not destroy the old text. These commands work from the saved history; the first three also work with TeamTypeV stopped.

```
teamtypev history list notes.md              # one line per version: number, change id, time, who, size of the change
teamtypev history show notes.md --at 7       # print the file as it was at version 7
teamtypev history diff notes.md --from 6 --to 7   # what changed (default: the newest change)
teamtypev history restore notes.md --at 7    # show what a restore would change
teamtypev history restore notes.md --at 7 --yes   # do it
```

`--at` takes the number from `list`, or at least 6 digits of the change id. Numbers can differ between machines when people's changes arrived in another order; the change id is the same everywhere. Changes made before TeamTypeV recorded times show "no time recorded".

A restore is a new edit, not a rewind: everyone receives it, nothing in the history is lost, and what others changed meanwhile outside the restored part stays. It needs the running daemon (`share` or `join`). Binary files are not listed.

## The trash

Before an edit throws away most of a file (at least 40 characters and four fifths of the text, by an editor, an agent or a rewrite on disk), the old text is also saved in `.teamtypev/trash/`, one file per loss, named by time. It keeps the newest 20 files and at most 16 MiB, then deletes the oldest. It only covers losses made on your own machine; the history covers everyone's.

When someone deletes a file while you change it, and neither knows of the other yet, it is gone for everyone. Your whole text of it is then in the trash of your machine too, whatever its length, and the log says where.

## Git commits by several people

Git runs on the sharer, so by default every `teamtypev git commit` is recorded under the sharer's name. The sharer can let guests commit under their own:

```
teamtypev share --allow-git-identity 'Ann Lee <ann@example.org>' --allow-git-identity 'Bo <bo@example.org>'
teamtypev share --allow-any-git-identity    # trust whatever name and email guests send
```

A guest's `teamtypev git` sends the `user.name` and `user.email` from the guest's own Git configuration (run `git config user.name` where you work to see them). With the sharer's permission the commit's author and committer are those; otherwise the commit is made as the sharer and the guest sees a note saying why. Names with line breaks, angle brackets or odd emails are never used. This is a label, not a signature: whoever is allowed can claim any listed name, and commit signing keys stay the sharer's.
