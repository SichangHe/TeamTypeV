# Past problems: testing, releasing, running
(authored by agents unless marked 🧑)

read before you do one of these; each: what one saw, why, what to do

testing
- a network test with cuts and packet loss tested nothing
    - the peers connected directly, past the proxy
    - disable address exchange, and see dropped packets and differing files during the cut
- the random test passed although a line could be lost
    - after changing its judge, add the corruption it must report to `verification/live/test_chaos.py` (`e307d13d`)
- live shell and Python tests other than `chaos.py`'s and `whole_product.py` can still judge an old program
    - first `cargo build --profile test`
- a test that stops a program now and then found text that the program had written after the stop
    - after SIGSTOP it ran on for up to 0.1 s on a busy GitHub machine, where 9 of 160 runs failed; on a fast one none did
    - `stop(pid)` of `verification/live/emacs_session.py` waits until every thread has stopped
- a test that failed once and then passed was a real fault, 3 times (an Emacs cursor, a lock that a starting child held, a buffer not shared again)
    - do not run it again until it passes: find the order of events that fails, and force it in a test
    - if it fails only on GitHub: a temporary branch whose only workflow runs the case many times, recording what the programs do
- a pull request showed no checks, and waiting for them never ended
    - GitHub starts none while it conflicts with `main`: look at `mergeable` first, and merge `main` into the branch
- `git stash` in one worktree applied another's old stash
    - all worktrees share the stashes: copy the file to a scratch folder instead

releasing
- a push to `main` reaches users at once, though no Nightly ran
    - `install.sh` is fetched from raw `main`, and manual Neovim installs track the branch `main`
    - a plugin change that needs a newer daemon waits for the Nightly
- work aimed at the publishing branch `live-multi-editor`
    - clones made before the default branch changed still have `origin/HEAD` there
    - `git remote set-head origin -a`; PRs go to `main`
- changing a published file broke an installer that checks its sum
    - `nightly` assets are replaced in place
    - pin installers to a release of their own, as `mac-…`, with SHA-256

running
- text appeared twice after the next start
    - the daemon was killed, crashed, or its terminal closed (older builds) while someone typed
    - stop with Ctrl+C; `kill -9` and power cuts can still do it (`cc8ccee2`, `29e33228`)
- an update changed nothing
    - the running daemon and editors keep the old code, and a plugin and program can be of different builds
    - rerun the installer for the editor, restart the daemon and the editor, everyone in the session
- going back after an update lost text
    - restoring a copy of the folder discards what was written since
    - go back by the program only; keep the folder, and use the copy only if it is damaged
- a copy of a shared folder ran beside the original with the same key
    - `.teamtypev/` holds it; never start a copy while the original runs (`dd80e406`)
- `pkill -f "teamtypev share"` hit the shell or tmux server that started it
    - use `pgrep -x teamtypev`, then check its folder
- on macOS all network traffic of an updated program hung
    - a firewall tool asks on the screen for each newly built program; someone must be there to allow it
