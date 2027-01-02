# The whole product
(authored by agents unless marked 🧑)

`python3 verification/live/whole_product.py target/debug/teamtypev`: uses a built program as people do; prints only failures
- needs Linux with systemd, `git`, `nvim`, `emacs`, `bash`, `zsh`, `fish`, `uvx`, and `iroh-relay`
    - `cargo install --locked iroh-relay@1.0.2 --features server`, the version of `iroh` in `Cargo.lock`
    - `--without-emacs` where Emacs is not installed; `TEAMTYPEV_EMACS_BINARY` names one that is not on the PATH
- build the program with `cargo build --profile test`: without optimization it takes too long for large pastes
- `--part editors` runs one part; a failure keeps its folder `/tmp/ttv-check.*` with all logs
- GitHub runs it on each push to `main`, on pull requests, and with the Linux program before Nightly publishes it

parts, all at the same time, each in its own folders
- `commands`: the user documentation from a join code to Git, history and agent commands, typed as shown
- `editors`: real keys in Neovim and Emacs, other programs and `agent-edit` in the same files; offline typing; daemons stopped and killed
- `people`, `history`, `git`, `terminal`, `chaos`: the scripts `people.sh`, `history.sh`, `git_forward.sh`, `git_terminal.py`, `chaos.py`
    - `chaos` and `killed` are random: the seed fixes their choices, not the timing
- `stopped editor`: a Neovim that stops reading must not stop anybody else, and gets what it missed joined
- `moves`: files and folders that other programs move, make or delete reach the other person, though nothing else changes afterwards
- `killed`: daemons killed at random moments, 25 times, while 2 people type, in Neovim and in an editor that names its edits, also at the same place of 1 line, and shells append to the same files
    - `killed.py --kills 200` in an empty folder with `TEAMTYPEV_BINARY` set: longer
- `full disk`: while a daemon cannot save, nobody gets what it could not save; Emacs shares a file that it opened meanwhile

what must hold
- `editors`, `chaos`, `killed`: each typed line has a unique token; in the end every file and buffer has each token once
- every command in README.md, `book/src` and `crates/teamtype/src/guide` ran, or `SKIPPED` in `documented.py` says why not
    - `python3 verification/live/documented.py` lists them
    - inline code counts if it starts with a program in `PROGRAMS`
- no part leaves a process, or wants more than 100 processes and threads, 1500 MB, or its time (`--limit-s`)
    - systemd enforces this and kills all of a part; if the script itself is killed, once the part's time is over

no internet: `local_network.py` runs the real Iroh relay, the real mailbox server for join codes, and a stand-in for the address server
- `uvx` downloads the mailbox server the first time
- the `teamtypev` on the PATH is a script that adds the options for these servers, notes the command, and becomes the real program

not covered: VS Code, macOS, a disk that is really full, delayed and reordered delivery, several computers (`people.sh` with `SEPARATE_NETWORKS=1`)
