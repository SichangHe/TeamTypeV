# Past problems: testing, releasing, running
(authored by agents unless marked 🧑)

read before you do one of these; each: what one saw, why, what to do

testing
- end-to-end and live tests judged an old program
    - they run `target/debug/teamtypev`, which `cargo test` for another package does not rebuild
    - first `cargo build --profile test`
- a network test with cuts and packet loss tested nothing
    - the peers connected directly, past the proxy
    - disable address exchange, and see dropped packets and differing files during the cut
- the random test passed although a line could be lost
    - its judge stopped requiring a line after a refused deletion, or accepted it from the wrong file
    - after changing the judge, corrupt files on purpose; it must report it (`e307d13d`, `c5078165`)

releasing
- a push to `main` reaches users at once, though no Nightly ran
    - `install.sh` is fetched from raw `main`, and manual Neovim installs track the branch `main`
    - a plugin change that needs a newer daemon waits for the Nightly
- work aimed at the publishing branch `live-multi-editor`
    - clones made before the default branch changed still have `origin/HEAD` there
    - `git remote set-head origin -a`; PRs go to `main`
- a tag `v…` publishes through `release.yml`, without the whole-product check of the Nightly
- the published files were not the tested ones
    - a second run without `stage_only` builds anew
    - test the draft's files, upload these to the release `nightly`, move the tag `nightly`, set its notes, delete the draft
- a second Nightly run cancels the first, maybe halfway through publishing: 1 at a time
- failed or cancelled runs leave `build-…` releases and tags: delete them
- commits with `[skip ci]` left `main` unchecked until a later push
    - before a release, see all checks pass on the very commit (`48ff24b3`, `b9fec4cd`)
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
