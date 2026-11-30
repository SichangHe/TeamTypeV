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
#[command(about = "TeamTypeV: collaborative editing of local text files.", long_about = None)]
#[command(propagate_version = true)]
#[command(after_help = "More help:
  teamtypev guide           list the help pages
  teamtypev guide files     a file or image does not show up for the other person
  teamtypev guide slow      joining or syncing feels slow
  teamtypev guide history   get an earlier version back; commit under your own name")]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
    /// The shared directory. Defaults to current directory.
    #[arg(long, global = true)]
    pub directory: Option<PathBuf>,
}

#[derive(Args)]
pub struct ShareJoinFlags {
    /// Deprecated no-op: version-control directories are never synchronized.
    #[arg(long)]
    pub no_sync_vcs: bool,
    /// Deprecated no-op: Git commands run on the sharer.
    #[arg(long)]
    pub sync_vcs: bool,
    /// Use an alternative Magic Wormhole mailbox server relay url
    #[arg(long)]
    pub magic_wormhole_relay: Option<String>,
    /// Use an alternative Iroh relay url
    #[arg(long)]
    pub iroh_relay: Option<String>,
    /// Use an alternative Iroh DNS origin domain.
    #[arg(long)]
    pub iroh_dns_domain: Option<String>,
    /// Use an alternative Iroh Pkarr relay server.
    #[arg(long)]
    pub iroh_pkarr_relay: Option<String>,
    #[arg(long)]
    /// The name that others see next to your cursor. Defaults to your Git username.
    pub username: Option<String>,
    /// Create a new temporary directory and use it as the shared directory.
    /// The temporary directory is removed on exit.
    /// The temporary directory is created in `$XDG_CACHE_DIR/teamtypev/`,
    /// or if `XDG_CACHE_DIR` is not set in `$HOME/.cache/teamtypev/`,
    /// or if `HOME` is not set in `/home/$USER/.cache/teamtypev/`.
    #[arg(short, long)]
    pub temporary_directory: bool,
}

#[derive(Subcommand)]
pub enum Commands {
    /// Share a directory with a new peer.
    #[command(
        after_help = "A file or image missing for the other person? It is probably ignored \
        (for example by a .gitignore). Run `teamtypev guide files`."
    )]
    Share {
        /// Re-initialize the history of the shared directory. You will loose previous history.
        #[arg(long)]
        init: bool,
        /// Do not generate a join code. To prevent unintended sharing or simply if you want to
        /// keep Magic Wormhole out of the loop.
        #[arg(long)]
        no_join_code: bool,
        /// Print the secret address. Useful for sharing with multiple people.
        #[arg(long)]
        show_secret_address: bool,
        /// Let guests reach this local TCP port, for example a web editor, by running
        /// `teamtypev tunnel` with the secret address.
        #[arg(long)]
        forward_port: Option<u16>,
        /// Let guests commit under this Git identity, written `Name <email>`, when they run
        /// `teamtypev git commit`; they send the name and email from their own Git configuration.
        /// Repeat for several people. Without it, guests' commits carry your identity.
        #[arg(long)]
        allow_git_identity: Vec<String>,
        /// Let guests commit under whatever name and email their own Git configuration has.
        #[arg(long)]
        allow_any_git_identity: bool,
        #[command(flatten)]
        shared_flags: ShareJoinFlags,
    },
    /// Join a shared directory via a join code, or connect to the most recent one.
    #[command(
        after_help = "A file or image missing here? The sharer's ignore rules decide what \
        is shared. Run `teamtypev guide files`. Joining feels slow? Run `teamtypev guide slow`."
    )]
    Join {
        /// Specify to connect to a new peer. Otherwise, try to connect to the most recent peer.
        join_code: Option<String>,
        #[command(flatten)]
        shared_flags: ShareJoinFlags,
    },
    /// Show a help page, for example `teamtypev guide files` when an image does not show up for
    /// the other person. Without a topic, list the pages.
    Guide {
        /// The page to show: files (also images, ignore) or slow (also perf), or history (also restore, git-users).
        topic: Option<String>,
    },
    /// Print where time went in the latest run (joining, syncing, writing files), from the
    /// timing records TeamTypeV keeps in `.teamtypev/perf.log`. Paste the output into a message
    /// when something feels slow. The records hold durations and counts only, never file names,
    /// text, or secret addresses, and use at most 512 KiB.
    Perf,
    /// Open a JSON-RPC connection to the TeamTypeV daemon on stdin/stdout. Used by text editor plugins.
    Client,
    /// Reach the port a sharer forwards (`share --forward-port`) on localhost. Needs no shared
    /// directory.
    Tunnel {
        /// The sharer's secret address.
        secret_address: String,
        /// The local port to listen on.
        #[arg(long, default_value_t = 8080)]
        port: u16,
    },
    /// Run Git on the sharer after synchronizing your edits; terminals support interactive Git.
    #[command(disable_help_flag = true, disable_version_flag = true)]
    Git {
        #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
        args: Vec<std::ffi::OsString>,
    },
    /// List, show, compare and restore earlier versions of a file, from the history TeamTypeV
    /// keeps of everything everyone typed. See `teamtypev guide history`.
    History {
        #[command(subcommand)]
        action: HistoryAction,
    },
    /// Replace one exact piece of text in a file through the running daemon. For command line
    /// tools such as coding agents.
    ///
    /// Use this instead of writing a shared file directly: the daemon ignores disk writes to files
    /// open in an editor, and a direct write can undo other people's edits.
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
    /// Show what changed in files since the agent last read them with `agent-read` or wrote them
    /// with `agent-edit`, as unified diffs. Does not tell who made the changes.
    AgentDiff {
        /// File path relative to the shared directory; all files the agent has snapshots of if
        /// left out.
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
        file: PathBuf,
        /// A version number from `history list`, or at least 6 digits of its change id.
        #[arg(long)]
        at: String,
    },
    /// Show what changed between two versions as a unified diff; by default between the version
    /// before the newest and the newest.
    Diff {
        file: PathBuf,
        #[arg(long)]
        from: Option<String>,
        #[arg(long)]
        to: Option<String>,
    },
    /// Make the file hold the text it had at a version. Without `--yes` only shows what would
    /// change. The restore is a new edit that everyone receives, so nothing in the history is
    /// lost, and what others changed meanwhile outside the restored part stays. Needs the daemon.
    Restore {
        file: PathBuf,
        #[arg(long)]
        at: String,
        /// Do it, instead of only showing the difference.
        #[arg(long)]
        yes: bool,
    },
}
