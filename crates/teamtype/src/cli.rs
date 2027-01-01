// SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 axelmartensson <axel.martensson@hotmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::path::PathBuf;

use clap::{Args, Parser, Subcommand};

// TODO: Define these constants in the teamtypev crate, and use them here.
#[derive(Parser)]
// 🧑 "change all mentioning of TeamType ... let's do TeamTypeV instead of X"
#[command(
    about = "TeamTypeV: edit a directory's files together, live, each in your own editor.",
    long_about = None
)]
#[command(propagate_version = true)]
// 🧑 "CLIs should be natural, self-explanatory to use by having logical help page trees."
// Clap cannot group subcommands under headings, so the list is written here; a test checks that
// it names every command.
#[command(help_template = "{about}

{usage-heading} {usage}

Start (keep it running while you work):
  share       Share this directory; prints the join code to give to the other person
  join        Join a shared directory with a join code, or reconnect to the last one

While it runs:
  git         Run a Git command in the sharer's repository
  history     List, show, compare and restore earlier versions of a file

Help:
  guide       Read a help page; `teamtypev guide` lists them
  perf        Print where time went, to send along when something feels slow
  help        Print this message, or the help of a command: `teamtypev help share`

For editor plugins and other programs:
  client      Connect an editor plugin to the TeamTypeV running here
  save        Save an editor's text into a shared file, merged with what others did
  tunnel      Reach a port that the sharer forwards
  agent-read  Print a file and remember it for `agent-diff`
  agent-edit  Replace one exact piece of text in a file
  agent-diff  Show what changed since `agent-read` or `agent-edit`

Options:
{options}{after-help}")]
#[command(
    after_help = "First time? Run `teamtypev guide start`. Other help pages:
  teamtypev guide files     a file or image does not show up for the other person
  teamtypev guide slow      joining or syncing feels slow
  teamtypev guide history   get an earlier version back; commit under your own name
  teamtypev guide git       use Git from a joined directory

Resources:
  share, join   One process each, running until you stop it. For a few text files: under 1% of a
                CPU core on average, 30 to 80 MB of memory. Memory and starting time grow with
                the shared text and its whole edit history. Each edit is saved in
                `.teamtypev/doc` before anyone else gets it.
  git           Runs Git on the sharer's computer, at the cost of that Git command.
  history       Short, but loads the text and its whole edit history into memory.
  the others    Very little CPU, memory and disk I/O."
)]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
    /// The shared directory, if it is not the current directory.
    #[arg(long, global = true)]
    pub directory: Option<PathBuf>,
}

/// The heading of the options few people need, so that they come after the everyday ones.
const NETWORK: &str = "Network (rarely needed)";

#[derive(Args)]
pub struct ShareJoinFlags {
    /// Deprecated no-op: version-control directories are never synchronized.
    #[arg(long, hide = true)]
    pub no_sync_vcs: bool,
    /// Deprecated no-op: Git commands run on the sharer.
    #[arg(long, hide = true)]
    pub sync_vcs: bool,
    /// Use another Magic Wormhole mailbox server, which passes join codes.
    #[arg(long, value_name = "URL", help_heading = NETWORK)]
    pub magic_wormhole_relay: Option<String>,
    /// Use another Iroh relay, which passes traffic when no direct connection works.
    #[arg(long, value_name = "URL", help_heading = NETWORK)]
    pub iroh_relay: Option<String>,
    /// Use another Iroh DNS origin domain.
    #[arg(long, value_name = "DOMAIN", help_heading = NETWORK)]
    pub iroh_dns_domain: Option<String>,
    /// Use another Iroh Pkarr relay server.
    #[arg(long, value_name = "URL", help_heading = NETWORK)]
    pub iroh_pkarr_relay: Option<String>,
    #[arg(long, value_name = "NAME")]
    /// The name that others see next to your cursor. Defaults to your Git username.
    pub username: Option<String>,
    /// Use a new, empty temporary directory as the shared directory; it is removed on exit.
    ///
    /// The temporary directory is created in `$XDG_CACHE_DIR/teamtypev/`,
    /// or if `XDG_CACHE_DIR` is not set in `$HOME/.cache/teamtypev/`,
    /// or if `HOME` is not set in `/home/$USER/.cache/teamtypev/`.
    #[arg(short, long)]
    pub temporary_directory: bool,
}

#[derive(Subcommand)]
pub enum Commands {
    /// Share this directory with other people.
    ///
    /// Prints a join code. The other person runs `teamtypev join CODE` in an empty directory and
    /// gets the files. Each code works once; a new one is printed after each join.
    ///
    /// Keep this running while you work together, and open files from this directory in your
    /// editor. Stop with Ctrl+C. Run it again later to continue: people who joined before
    /// reconnect without a code.
    ///
    /// It takes little CPU and disk I/O; memory grows with the shared text and its edit history.
    #[command(after_help = "First time? Run `teamtypev guide start`.
A file or image missing for the other person? It is probably ignored (for example by a
.gitignore). Run `teamtypev guide files`.")]
    Share {
        /// Start a new history for the shared directory, losing the previous one.
        ///
        /// People who joined before must join again.
        #[arg(long)]
        init: bool,
        /// Print no join code; only people who have the secret address can connect.
        #[arg(long)]
        no_join_code: bool,
        /// Print the secret address, for sharing with several people.
        ///
        /// Any number of people can connect with it, again and again: they put it in their
        /// `.teamtypev/config` as `peer=ADDRESS`, then run `teamtypev join`.
        #[arg(long)]
        show_secret_address: bool,
        /// Let guests reach this local TCP port, for example a web editor.
        ///
        /// They run `teamtypev tunnel` with the secret address.
        #[arg(long, value_name = "PORT")]
        forward_port: Option<u16>,
        /// Let guests commit under this Git identity, written `Name <email>`.
        ///
        /// It is used when they run `teamtypev git commit`; they send the name and email from
        /// their own Git configuration. Repeat for several people. Without it, guests' commits
        /// carry your identity.
        #[arg(long, value_name = "IDENTITY")]
        allow_git_identity: Vec<String>,
        /// Let guests commit under whatever name and email their own Git configuration has.
        #[arg(long)]
        allow_any_git_identity: bool,
        #[command(flatten)]
        shared_flags: ShareJoinFlags,
    },
    /// Join a directory that someone shares.
    ///
    /// Run it in an empty directory, with the join code that the sharer's `teamtypev share`
    /// printed. The sharer's files appear here. In a directory that has files, it asks first:
    /// a file here that differs from the sharer's file of the same name is replaced by it and
    /// kept as NAME.conflict-..., and the other files here are sent to everyone.
    ///
    /// Keep this running while you work together, and open files from this directory in your
    /// editor. Stop with Ctrl+C. Run `teamtypev join` without a code later to reconnect.
    ///
    /// It takes little CPU and disk I/O; memory grows with the shared text and its edit history.
    #[command(after_help = "First time? Run `teamtypev guide start`.
A file or image missing here? The sharer's ignore rules decide what is shared. Run
`teamtypev guide files`. Joining feels slow? Run `teamtypev guide slow`.")]
    Join {
        /// The join code from the sharer, such as 5-paragraph-bedlamp.
        ///
        /// Leave it out to reconnect to the sharer this directory joined last.
        #[arg(value_name = "CODE")]
        join_code: Option<String>,
        #[command(flatten)]
        shared_flags: ShareJoinFlags,
    },
    /// Read a help page; without a topic, list the pages.
    ///
    /// For example `teamtypev guide start` for a first session, or `teamtypev guide files` when
    /// an image does not show up for the other person.
    Guide {
        /// The page to show: start, files, slow, history or git.
        #[arg(value_name = "TOPIC")]
        topic: Option<String>,
    },
    /// Print where time went, to send along when something feels slow.
    ///
    /// Covers the latest run (joining, syncing, writing files), from the timing records TeamTypeV
    /// keeps in `.teamtypev/perf.log`. Paste the output into a message when something feels
    /// slow. The records hold durations and counts only, never file names, text, or secret
    /// addresses, and use at most 512 KiB. See `teamtypev guide slow`.
    Perf,
    /// Save an editor's text into a shared file, merged with what others did.
    ///
    /// For editor plugins that lost their connection. Standard input holds one message with a
    /// `Content-Length` header, as `client` takes them:
    /// `{"base": .., "text": .., "session": .., "sent": [{"session": .., "n": .., "text": ..}]}`.
    /// `base` is the text last in common with TeamTypeV, `text` the editor's now, `session` a new
    /// random name for each run. `sent` lists, oldest first, the edits of the editor's own session
    /// that were not answered, then `{"session": .., "n": 1, "text": ..}` of each `save` since that
    /// did not succeed. Keep `base` until one succeeds.
    /// Input that is cut off changes nothing. Ends by itself. Without a running `share` or `join`
    /// it loads the saved history itself, which takes as long and as much memory as their start.
    Save {
        /// The shared file that gets the text.
        file: PathBuf,
    },
    /// Connect an editor plugin to the TeamTypeV running here.
    ///
    /// Opens a JSON-RPC connection to the daemon (the running `teamtypev share` or `join`) on
    /// stdin/stdout. Editor plugins start this themselves.
    Client {
        /// Keep the editor's session here: the plugin only tells changes and applies patches.
        ///
        /// Appends every change to a file in `.teamtypev/tabs/`; else takes very little.
        #[arg(long)]
        session: bool,
    },
    /// Reach a port that the sharer forwards (`share --forward-port`) on localhost.
    ///
    /// Needs no shared directory.
    Tunnel {
        /// The sharer's secret address, printed by `share --show-secret-address`.
        #[arg(value_name = "ADDRESS")]
        secret_address: String,
        /// The local port to listen on.
        #[arg(long, default_value_t = 8080)]
        port: u16,
    },
    /// Run a Git command in the sharer's repository, after your edits arrived there.
    ///
    /// Everything after `git` goes to Git on the sharer's machine, for example
    /// `teamtypev git status` or `teamtypev git commit -m "Fix typo"`. Terminals support
    /// interactive Git such as commit editors and `add -p`. To type plain `git` instead, run
    /// `source .teamtypev/activate` first. See `teamtypev guide git`.
    #[command(disable_help_flag = true, disable_version_flag = true)]
    Git {
        /// The Git command and its arguments.
        #[arg(
            trailing_var_arg = true,
            allow_hyphen_values = true,
            value_name = "ARGS"
        )]
        args: Vec<std::ffi::OsString>,
    },
    /// List, show, compare and restore earlier versions of a file.
    ///
    /// TeamTypeV keeps a history of everything everyone typed. See `teamtypev guide history`.
    History {
        #[command(subcommand)]
        action: HistoryAction,
    },
    /// Replace one exact piece of text in a file. For tools such as coding agents.
    ///
    /// The replacement goes through the running daemon.
    ///
    /// Use this instead of writing a shared file directly: writing back a whole file that you read
    /// earlier undoes what other people changed in between.
    ///
    /// How it works: teamtypev reads the file's current content itself, requires `--old` to occur
    /// in it exactly once, and replaces only that occurrence with `--new`. Text outside `--old` is
    /// never touched, so the edit cannot revert changes others made elsewhere, even if the caller's
    /// own copy of the file is stale. If someone changed the text inside `--old`, the edit is
    /// rejected and nothing changes.
    ///
    /// Recipe:
    ///   1. Read the file.
    ///   2. Pick the smallest piece of text you want to change, plus enough surrounding text to
    ///      make it unique; pass it as `--old`, and its new version as `--new`.
    ///   3. If rejected, read the file again and redo step 2. Never reuse `--old`/`--new` files
    ///      left over from an earlier attempt.
    ///
    /// Make one call per change rather than replacing the whole file: a whole-file `--old` is
    /// rejected as soon as anyone edits anything.
    ///
    /// After 30 seconds a submitted edit keeps waiting for confirmation. Interrupting the
    /// command cannot cancel it. If the reply is lost, check the shared text before retrying.
    ///
    /// Example:
    ///   teamtypev agent-edit --file notes.md --old 'teh cat' --new 'the cat'
    #[command(verbatim_doc_comment)]
    AgentEdit {
        /// File path relative to the shared directory.
        #[arg(long)]
        file: PathBuf,
        /// Exact text to replace; it must occur exactly once in the file.
        #[arg(long, required_unless_present = "old_file")]
        old: Option<String>,
        /// File holding the text to replace, for text too large for an argument.
        #[arg(long, conflicts_with = "old")]
        old_file: Option<PathBuf>,
        /// Text to put in its place.
        #[arg(long, required_unless_present = "new_file")]
        new: Option<String>,
        /// File holding the text to put in its place.
        #[arg(long, conflicts_with = "new")]
        new_file: Option<PathBuf>,
        /// Whose snapshot to update to the edited content, for `agent-diff`.
        #[arg(long, env = "TEAMTYPEV_AGENT", default_value = "agent")]
        agent: String,
    },
    /// Print a file and remember its content as the agent's snapshot, for `agent-diff`.
    AgentRead {
        /// File path relative to the shared directory.
        #[arg(long)]
        file: PathBuf,
        /// Whose snapshot this is; agents sharing a directory should use distinct names.
        #[arg(long, env = "TEAMTYPEV_AGENT", default_value = "agent")]
        agent: String,
    },
    /// Show what changed in files since the agent last read or edited them.
    ///
    /// Prints unified diffs against the snapshots that `agent-read` and `agent-edit` keep. Does
    /// not tell who made the changes.
    AgentDiff {
        /// File path relative to the shared directory; every file with a snapshot if left out.
        #[arg(long)]
        file: Option<PathBuf>,
        /// Whose snapshots to compare with.
        #[arg(long, env = "TEAMTYPEV_AGENT", default_value = "agent")]
        agent: String,
    },
}

#[derive(Subcommand)]
pub enum HistoryAction {
    /// List the versions of a file: number, change id, time, who, and how much changed.
    List {
        /// File path relative to the shared directory.
        file: PathBuf,
        /// Show only the newest this many versions.
        #[arg(long, default_value_t = 50)]
        limit: usize,
    },
    /// Print a file as it was at a version.
    Show {
        /// File path relative to the shared directory.
        file: PathBuf,
        /// A version number from `history list`, or at least 6 digits of its change id.
        #[arg(long, value_name = "VERSION")]
        at: String,
    },
    /// Show what changed between two versions, as a unified diff.
    ///
    /// By default between the version before the newest and the newest.
    Diff {
        /// File path relative to the shared directory.
        file: PathBuf,
        /// The older version, as for `history show --at`; the one before `--to` if left out.
        #[arg(long, value_name = "VERSION")]
        from: Option<String>,
        /// The newer version; the newest if left out.
        #[arg(long, value_name = "VERSION")]
        to: Option<String>,
    },
    /// Make a file hold the text it had at a version.
    ///
    /// Without `--yes`, only shows what would change. The restore is a new edit that everyone
    /// receives, so nothing in the history is lost, and what others changed meanwhile outside
    /// the restored part stays. Needs the running `teamtypev share` or `join`.
    Restore {
        /// File path relative to the shared directory.
        file: PathBuf,
        /// The version to restore: a number from `history list`, or 6 digits of its change id.
        #[arg(long, value_name = "VERSION")]
        at: String,
        /// Do it, instead of only showing the difference.
        #[arg(long)]
        yes: bool,
    },
}
