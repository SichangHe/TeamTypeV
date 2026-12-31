// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 axelmartensson <axel.martensson@hotmail.com>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::io::Write;
use std::io::{stdin, stdout};
use std::path::{Path, PathBuf};
use std::process::exit;
use std::sync::atomic::{AtomicBool, Ordering};
use std::{env, panic};

use anyhow::bail;
use anyhow::{Context, Result};
use clap::{CommandFactory as _, FromArgMatches as _};
use microxdg::XdgApp;
use teamtypev::jsonrpc_forwarder::{JSONRPCForwarder, UnixJSONRPCForwarder};
use teamtypev::{
    config::{self, AppConfig},
    daemon::Daemon,
    logging, sandbox,
};
use tempfile::{TempDir, tempdir_in};
use tokio::signal;
use tracing::{debug, info, warn};

use self::cli::{Cli, Commands, ShareJoinFlags};

mod agent_core;
mod agent_edit;
mod cli;

fn has_teamtypev_directory(dir: &Path) -> bool {
    let teamtypev_dir = dir.join(config::CONFIG_DIR);
    // Using the sandbox method here is technically unnecessary,
    // but we want to really run all path operations through the sandbox module.
    sandbox::exists(dir, &teamtypev_dir).expect("Failed to check") && teamtypev_dir.is_dir()
}

/// Everything is saved and answered, and only background tasks are still being cancelled.
static HAS_STOPPED: AtomicBool = AtomicBool::new(false);

#[tokio::main]
async fn main() -> Result<()> {
    let default_panic = panic::take_hook();
    panic::set_hook(Box::new(move |info| {
        if HAS_STOPPED.load(Ordering::Relaxed) {
            // Iroh waits for its relay tasks with `join_all`, which panics when the runtime
            // cancels one of them first. That ends only its own task.
            debug!("A background task panicked while the program ended: {info}");
            return;
        }
        default_panic(info);
        exit(1);
    }));

    let version = option_env!("TEAMTYPEV_VERSION").unwrap_or(env!("CARGO_PKG_VERSION"));
    let arg_matches = Cli::command().version(version).get_matches();
    let cli = match Cli::from_arg_matches(&arg_matches) {
        Ok(cli) => cli,
        Err(e) => e.exit(),
    };

    logging::initialize(matches!(
        cli.command,
        Commands::Client { .. } | Commands::Save { .. }
    ))
    .context("Failed to initialize logging")?;

    if let Commands::Guide { topic } = &cli.command {
        return match teamtypev::guide::page(topic.as_deref()) {
            Ok(text) => {
                print!("{text}");
                Ok(())
            }
            Err(message) => {
                eprintln!("{message}");
                exit(2);
            }
        };
    }

    if let Commands::Tunnel {
        secret_address,
        port,
    } = &cli.command
    {
        return teamtypev::peer::run_tunnel(secret_address, *port).await;
    }

    if let Commands::Git { args } = &cli.command {
        let code = teamtypev::git_forward::client(cli.directory.as_deref(), args.clone()).await?;
        exit(code);
    }

    if matches!(cli.command, Commands::Perf) {
        print!("{}", teamtypev::perf::report(&get_directory(None, &cli)?));
        return Ok(());
    }

    let temporary_directory = get_temporary_directory(&cli)?;
    let directory = get_directory(temporary_directory.as_ref(), &cli)?;
    if matches!(cli.command, Commands::Share { .. } | Commands::Join { .. }) {
        teamtypev::editor::ensure_alone(&directory)?;
    }
    match &cli.command {
        Commands::Share { .. } => {
            setup_teamtypev_directory(&directory, temporary_directory.as_ref(), Some("Share"))?;
        }
        Commands::Join { .. } => {
            // Asked before anything is created or looked up: a join code works once, so it must
            // not be used up by a join that the user then declines.
            let question = (!confirm_overwrite(&directory)?).then_some("Join from");
            setup_teamtypev_directory(&directory, temporary_directory.as_ref(), question)?;
        }
        // Only `share` and `join` make a directory a shared one.
        _ if !has_teamtypev_directory(&directory) => bail!(
            "'{}' is not a shared directory: neither `teamtypev share` nor `teamtypev join` has run in it. Go to the shared directory, or name it with --directory.",
            directory.display()
        ),
        _ => {}
    }

    if matches!(cli.command, Commands::Share { .. } | Commands::Join { .. }) {
        // Before the join code, which works once, is used.
        sandbox::check_can_exchange(&directory).inspect_err(|_| {
            // Leaves no trace of a first try: this removes it only if it is still empty.
            let _ = std::fs::remove_dir(directory.join(config::CONFIG_DIR));
        })?;
    }

    // TODO: If the result of this joined future handles were to go out of scope and hence be
    // dropped, *some* but not all parts of the daemon would shut down. Notably the local socket
    // will go away but the remote networking connections would stay up! This is a fundamental issue
    // with the daemon module and merits refactoring so the long running socket and network
    // listeners properly listen to the mpsc channel or receive and process a cancellation token.
    if !matches!(cli.command, Commands::Client { .. }) {
        teamtypev::perf::init(&directory);
        teamtypev::perf::event("proc.start", &[]);
    }

    teamtypev::daemon::end_program_when_directory_is_lost();
    let daemon = match cli.command {
        Commands::Perf => unreachable!("Handled before the daemon starts"),
        Commands::Client { session } => return run_client(directory.clone(), session).await,
        Commands::Save { file } => {
            let saved = teamtypev::editor_session_shell::save(&directory, &file).await;
            // A thread that reads stdin, or a daemon that cannot store, would keep the program.
            exit(match saved {
                Ok(()) => 0,
                Err(error) => {
                    eprintln!("Error: {error:?}");
                    1
                }
            });
        }
        Commands::Git { .. } => unreachable!("Handled before directory setup"),
        Commands::Guide { .. } | Commands::Tunnel { .. } => {
            unreachable!("Handled before the directory setup")
        }
        Commands::AgentEdit {
            file,
            old,
            old_file,
            new,
            new_file,
            agent,
        } => {
            let [old, new] =
                [(old, old_file), (new, new_file)].map(|(text, path)| match (text, path) {
                    (Some(text), _) => Ok(text),
                    (None, Some(path)) => std::fs::read_to_string(&path)
                        .with_context(|| format!("Could not read {}", path.display())),
                    (None, None) => bail!("Missing content for the agent edit"),
                });
            agent_edit::prepare_snapshot(&directory, &agent, &file)?;
            let timer = teamtypev::perf::timer("agent_edit.run");
            let (content, record) =
                agent_edit::run(&directory, &agent, &file, &old?, &new?).await?;
            timer.done(&[]);
            teamtypev::perf::flush();
            if let Err(error) =
                agent_edit::save_snapshot(&directory, &agent, &file, content.as_bytes())
            {
                agent_edit::tell(&format!(
                    "Agent edit succeeded, but saving its snapshot failed: {error}"
                ));
            }
            // Last: until here, the same command run again is told that the edit is in.
            if let Some(record) = record {
                record.remove();
            }
            // At once: killed while the program winds down, after its record is gone, it would
            // seem interrupted and be run again.
            exit(0);
        }
        Commands::History { action } => {
            return history_command(&directory, action).await;
        }
        Commands::AgentRead { file, agent } => {
            return agent_edit::read(&directory, &agent, &file);
        }
        Commands::AgentDiff { file, agent } => {
            return agent_edit::diff(&directory, &agent, file.as_deref());
        }
        Commands::Join { .. } => {
            let timer = teamtypev::perf::timer("join.resolve_peer");
            let join_config = parse_join_config(cli.command, directory.clone()).await?;
            timer.done(&[]);
            let timer = teamtypev::perf::timer("join.daemon_start");
            let daemon = run_daemon(join_config, false).await?;
            timer.done(&[]);
            Ok(daemon)
        }
        Commands::Share { init, .. } => {
            let share_config = parse_share_config(cli.command, directory.clone());
            let daemon = run_daemon(share_config, init).await;
            if daemon.is_ok() {
                info!(
                    "Sharing '{}'. Keep this running, and open files from this directory in your editor. Press Ctrl+C to stop.",
                    directory.display()
                );
            }
            daemon
        }
    }?;

    trap_shutdown().await;
    daemon.stop().await;
    teamtypev::perf::flush();
    HAS_STOPPED.store(true, Ordering::Relaxed);

    Ok(())
}

async fn run_daemon(app_config: AppConfig, init_doc: bool) -> Result<Daemon> {
    config::ensure_teamtypev_is_ignored(&app_config.base_dir)?;

    debug!("Starting TeamTypeV on {}.", app_config.base_dir.display());

    // Setup a new daemon from the derived config. Immediately join the handle because that's what
    // actually starts the local socket and any configured network connections. Return the result
    // so the calling context can determine when to terminate.
    Daemon::new(app_config, init_doc)
        .await
        .context("Could not start TeamTypeV here")
}

async fn parse_join_config(command: Commands, directory: PathBuf) -> Result<AppConfig> {
    if let Commands::Join {
        join_code,
        shared_flags:
            ShareJoinFlags {
                magic_wormhole_relay,
                iroh_relay,
                iroh_dns_domain,
                iroh_pkarr_relay,
                no_sync_vcs,
                sync_vcs,
                username,
                ..
            },
        ..
    } = command
    {
        if no_sync_vcs || sync_vcs {
            warn!(
                "--sync-vcs and --no-sync-vcs are deprecated no-ops; Git commands run on the sharer"
            );
        }
        let app_config_cli = AppConfig {
            max_waiting_bytes: None,
            base_dir: directory,
            peer: join_code.map(config::Peer::JoinCode),
            emit_join_code: false,
            emit_secret_address: false,
            forward_port: None,
            magic_wormhole_relay,
            iroh_relay,
            iroh_dns_domain,
            iroh_pkarr_relay,
            username,
            git_identities: teamtypev::git_identity::Policy::default(),
        };
        let mut app_config = AppConfig::from_config_file_and_cli(app_config_cli);
        app_config = app_config.resolve_peer().await.context("Could not join")?;
        Ok(app_config)
    } else {
        unreachable!("Only Join commands beget Join configs.")
    }
}

fn parse_share_config(command: Commands, directory: PathBuf) -> AppConfig {
    if let Commands::Share {
        no_join_code,
        shared_flags:
            ShareJoinFlags {
                magic_wormhole_relay,
                iroh_relay,
                iroh_dns_domain,
                iroh_pkarr_relay,
                no_sync_vcs,
                sync_vcs,
                username,
                ..
            },
        show_secret_address,
        forward_port,
        allow_git_identity,
        allow_any_git_identity,
        ..
    } = command
    {
        let git_identities = if allow_any_git_identity {
            teamtypev::git_identity::Policy::Any
        } else if allow_git_identity.is_empty() {
            teamtypev::git_identity::Policy::Off
        } else {
            teamtypev::git_identity::Policy::Allowed(
                allow_git_identity
                    .iter()
                    .map(|text| {
                        teamtypev::git_identity::Identity::parse(text).unwrap_or_else(|| {
                            eprintln!("--allow-git-identity wants `Name <email>`, got {text:?}");
                            exit(2)
                        })
                    })
                    .collect(),
            )
        };
        if no_sync_vcs || sync_vcs {
            warn!(
                "--sync-vcs and --no-sync-vcs are deprecated no-ops; Git commands run on the sharer"
            );
        }
        let app_config_cli = AppConfig {
            max_waiting_bytes: None,
            base_dir: directory,
            peer: None,
            emit_join_code: !no_join_code,
            emit_secret_address: show_secret_address,
            forward_port,
            magic_wormhole_relay,
            iroh_relay,
            iroh_dns_domain,
            iroh_pkarr_relay,
            username,
            git_identities,
        };
        let mut app_config = AppConfig::from_config_file_and_cli(app_config_cli);
        // Because of the "share" subcommand, explicitly don't connect anywhere.
        app_config.peer = None;
        app_config
    } else {
        unreachable!("Only Share commands beget Share configs.")
    }
}

async fn run_client(directory: PathBuf, is_session: bool) -> Result<()> {
    if is_session {
        teamtypev::editor_session_shell::run(&directory)
            .await
            .context("The editor session failed")?;
        // A thread that reads stdin would keep the program alive.
        exit(0);
    }
    let jsonrpc_forwarder = UnixJSONRPCForwarder {};
    jsonrpc_forwarder
        .connection(&directory)
        .await
        .context("JSON-RPC forwarder failed")
}

async fn trap_shutdown() {
    let interruption = async {
        signal::ctrl_c()
            .await
            .expect("unable to setup Ctrl+C handler");
    };

    #[cfg(unix)]
    let termination = async {
        signal::unix::signal(signal::unix::SignalKind::terminate())
            .expect("unable to setup SIGTERM handler")
            .recv()
            .await;
    };

    // The terminal window was closed. Unhandled, this ends the program between saving an editor's
    // edit and answering it, and the editor then sends that edit again after a restart.
    #[cfg(unix)]
    let hangup = async {
        if teamtypev::exec::hangup_is_ignored().await {
            std::future::pending::<()>().await;
        }
        signal::unix::signal(signal::unix::SignalKind::hangup())
            .expect("unable to setup SIGHUP handler")
            .recv()
            .await;
    };

    #[cfg(not(unix))]
    let termination = std::future::pending::<()>();
    #[cfg(not(unix))]
    let hangup = std::future::pending::<()>();

    tokio::select! {
        () = interruption => {
            info!("Got SIGINT (Ctrl+C), shutting down");
        }
        () = termination => {
            info!("Got SIGTERM, shutting down");
        }
        () = hangup => {
            info!("Got SIGHUP (terminal closed), shutting down");
        }
    }
}

fn get_temporary_directory(cli: &Cli) -> Result<Option<TempDir>> {
    match cli.command {
        Commands::Share {
            shared_flags:
                ShareJoinFlags {
                    temporary_directory,
                    ..
                },
            ..
        }
        | Commands::Join {
            shared_flags:
                ShareJoinFlags {
                    temporary_directory,
                    ..
                },
            ..
        } => {
            if temporary_directory {
                let temporary_directory_parent_directory = &get_app_cache_dir()?;
                Ok(Some(
                    tempdir_in(temporary_directory_parent_directory).with_context(|| {
                        format!(
                            "Failed to create a temporary directory in the directory {}",
                            temporary_directory_parent_directory.display()
                        )
                    })?,
                ))
            } else {
                Ok(None)
            }
        }
        Commands::Client { .. }
        | Commands::Save { .. }
        | Commands::Git { .. }
        | Commands::Tunnel { .. }
        | Commands::AgentEdit { .. }
        | Commands::AgentRead { .. }
        | Commands::History { .. }
        | Commands::AgentDiff { .. }
        | Commands::Guide { .. }
        | Commands::Perf => Ok(None),
    }
}

fn get_app_cache_dir() -> Result<PathBuf> {
    let xdg = XdgApp::new("teamtypev")?;
    let app_cache_dir = xdg.app_cache()?;
    let app_cache_dir_parent = app_cache_dir.parent().with_context(|| {
        format!(
            "Failed to get parent directory of the directory {}",
            app_cache_dir.display()
        )
    })?;
    // Using the sandbox method here is technically unnecessary,
    // but we want to really run all path operations through the sandbox module.
    sandbox::create_dir(app_cache_dir_parent, &app_cache_dir)?;
    Ok(app_cache_dir)
}

fn get_directory(temporary_directory: Option<&TempDir>, cli: &Cli) -> Result<PathBuf> {
    let directory = match temporary_directory {
        Some(temporary_directory) => &temporary_directory.path().to_path_buf(),
        None => match cli.directory {
            Some(ref directory) => directory,
            None => &get_current_directory()?,
        },
    };
    let directory = directory
        .canonicalize()
        .with_context(|| format!("Could not open the directory '{}'", directory.display()))?;
    Ok(directory)
}

/// Makes `directory` a shared one by creating `.teamtypev` in it. Asks first with `action`, what
/// the command does to the directory (`Share` or `Join from`); `None` when the user already
/// agreed to use this directory.
fn setup_teamtypev_directory(
    directory: &Path,
    temporary_directory: Option<&TempDir>,
    action: Option<&str>,
) -> Result<()> {
    if !has_teamtypev_directory(directory) {
        let teamtypev_dir = directory.join(config::CONFIG_DIR);
        let directory_is_temporary_directory = temporary_directory.is_some();
        if directory_is_temporary_directory {
            info!(
                "'{}' is the temporary directory that is used as a TeamTypeV directory.",
                &directory.display()
            );
            sandbox::create_dir(directory, &teamtypev_dir)?;
        } else if action.map_or(Ok(true), |action| {
            prompt_bool(&format!(
                "{action} '{}'? TeamTypeV has not been used here before; this creates a {}/ directory in it.",
                directory.display(),
                config::CONFIG_DIR
            ))
        })? {
            sandbox::create_dir(directory, &teamtypev_dir)?;
        } else {
            bail!(
                "Not started, because the answer was not y. Nothing was changed. Run the command in the directory you mean, or name it with --directory."
            );
        }
    }
    Ok(())
}

/// Joining replaces the directory's files with the sharer's versions. Asks before doing so to a
/// directory that has files and was not joined before; returns whether it asked.
fn confirm_overwrite(directory: &Path) -> Result<bool> {
    let marker = join_marker(directory);
    let has_files = std::fs::read_dir(directory)?
        .flatten()
        .any(|entry| entry.file_name() != config::CONFIG_DIR);
    if has_files && !marker.exists() {
        warn!(
            "'{}' is not empty. Joining replaces each file here that differs from the sharer's file of the same name (yours is kept next to it as NAME.conflict-...), and sends the other files here to everyone in the session.",
            directory.display()
        );
        if !prompt_bool("Join from this directory anyway?")? {
            bail!(
                "Not joined: nothing was changed, and the join code was not used. Join from an empty directory to keep these files as they are."
            );
        }
        return Ok(true);
    }
    if marker.exists() {
        info!("What you changed here since the last time is merged with the sharer's files.");
    }
    Ok(false)
}

fn join_marker(directory: &Path) -> PathBuf {
    directory.join(config::JOINED_MARKER)
}

fn get_current_directory() -> Result<PathBuf> {
    env::current_dir().context("Could not access current directory")
}

fn prompt_bool(question: &str) -> Result<bool> {
    print!("{question} (y/N): ");
    stdout().flush()?;
    let mut lines = stdin().lines();
    if let Some(Ok(line)) = lines.next() {
        match line.to_lowercase().as_str() {
            "y" | "yes" => Ok(true),
            _ => Ok(false),
        }
    } else {
        bail!("No answer could be read. Run the command in a terminal and answer y or n");
    }
}

async fn history_command(directory: &Path, action: cli::HistoryAction) -> Result<()> {
    use cli::HistoryAction::{Diff, List, Restore, Show};
    use teamtypev::history;
    let mut document = history::load(directory)?;
    match action {
        List { file, limit } => {
            let versions = history::versions(&mut document, &file)?;
            print!("{}", history::list(&versions, limit));
        }
        Show { file, at } => {
            let versions = history::versions(&mut document, &file)?;
            let version = history::pick(&versions, &at)?;
            let Some(text) = &version.text else {
                bail!("{} did not exist as text at that version", file.display());
            };
            print!("{text}");
        }
        Diff { file, from, to } => {
            let versions = history::versions(&mut document, &file)?;
            let to = match &to {
                Some(at) => history::pick(&versions, at)?,
                None => versions.last().context("no versions")?,
            };
            let from = if let Some(at) = &from {
                history::pick(&versions, at)?
            } else {
                let index = versions.iter().position(|v| v.hash == to.hash).unwrap_or(0);
                &versions[index.saturating_sub(1)]
            };
            print!("{}", history::diff(&file, from, to));
        }
        Restore { file, at, yes } => {
            let versions = history::versions(&mut document, &file)?;
            let version = history::pick(&versions, &at)?;
            let Some(text) = &version.text else {
                bail!("{} did not exist as text at that version", file.display());
            };
            let now = std::fs::read_to_string(directory.join(&file)).unwrap_or_default();
            let change = history::diff_texts(&file, &now, text);
            if change.is_empty() {
                println!("{} already holds that text.", file.display());
                return Ok(());
            }
            print!("{change}");
            if !yes {
                println!("Not restored. Run again with --yes to restore it.");
                return Ok(());
            }
            agent_edit::restore(directory, &file, text).await?;
            println!("Restored {}.", file.display());
        }
    }
    Ok(())
}

#[cfg(test)]
#[expect(clippy::disallowed_methods, reason = "a test starts programs itself")]
mod tests {
    use super::*;
    use std::process::{Command, Stdio};

    /// The main help is written by hand to group the commands, so it must not miss a command or a
    /// help page; and without line wrapping, every summary must fit a terminal line.
    #[test]
    fn main_help_names_every_command_and_guide_page_and_summaries_fit_a_line() {
        /// Adds the summaries of `command`, its arguments and subcommands that are missing or
        /// longer than a line to `bad`.
        fn check_summaries(command: &clap::Command, bad: &mut Vec<String>) {
            let name = command.get_name();
            let fits = |text: &str, n_chars| !text.is_empty() && text.len() <= n_chars;
            let about = command.get_about().unwrap_or_default().to_string();
            if !fits(&about, 80) {
                bad.push(format!("{name}: {about}"));
            }
            for arg in command.get_arguments().filter(|arg| !arg.is_hide_set()) {
                let help = arg.get_help().unwrap_or_default().to_string();
                if !fits(&help, 90) {
                    bad.push(format!("{name} {}: {help}", arg.get_id()));
                }
            }
            for subcommand in command.get_subcommands() {
                check_summaries(subcommand, bad);
            }
        }
        let mut command = Cli::command().version("test");
        command.build();
        let help = command.render_help().to_string();
        for subcommand in command.get_subcommands() {
            let name = subcommand.get_name();
            assert!(
                help.lines()
                    .any(|line| line.starts_with(&format!("  {name} "))),
                "{name} is missing from:\n{help}"
            );
        }
        for topic in teamtypev::guide::TOPICS {
            let page = format!("teamtypev guide {}", topic.names[0]);
            assert!(help.contains(&page), "{page} is missing from:\n{help}");
        }
        let mut bad = vec![];
        check_summaries(&command, &mut bad);
        assert!(bad.is_empty(), "missing or too long:\n{}", bad.join("\n"));
    }

    #[test]
    fn independent_state_leaves_upstream_directories_untouched() -> Result<()> {
        let directory = tempfile::tempdir()?;
        for name in [".teamtype", ".ethersync"] {
            std::fs::create_dir(directory.path().join(name))?;
            std::fs::write(
                directory.path().join(name).join("key"),
                b"upstream identity",
            )?;
        }
        setup_teamtypev_directory(directory.path(), Some(&directory), Some("Share"))?;
        assert!(directory.path().join(".teamtypev").is_dir());
        for name in [".teamtype", ".ethersync"] {
            assert_eq!(
                std::fs::read(directory.path().join(name).join("key"))?,
                b"upstream identity"
            );
        }
        let config = AppConfig {
            base_dir: directory.path().to_path_buf(),
            ..AppConfig::default()
        };
        assert_eq!(
            sandbox::enumerate_non_ignored_files(&config),
            [] as [PathBuf; 0]
        );
        std::fs::write(directory.path().join(".teamtypeignore"), "visible.txt\n")?;
        std::fs::write(directory.path().join("visible.txt"), "shared")?;
        assert_eq!(
            sandbox::enumerate_non_ignored_files(&config),
            vec![directory.path().join("visible.txt")]
        );
        Ok(())
    }

    /// Runs the real stdin prompt in a separate test process so parallel tests cannot consume it.
    fn check_overwrite(
        directory: &Path,
        answer: &str,
        expected: &str,
        prompts: bool,
    ) -> Result<()> {
        let mut child = Command::new(env::current_exe()?)
            .args(["--exact", "tests::overwrite_prompt_child", "--nocapture"])
            .env("TEAMTYPEV_TEST_OVERWRITE_DIR", directory)
            .env("TEAMTYPEV_TEST_OVERWRITE_RESULT", expected)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        child
            .stdin
            .take()
            .expect("piped stdin")
            .write_all(answer.as_bytes())?;
        let output = child.wait_with_output()?;
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&output.stdout)
                .contains("Join from this directory anyway? (y/N):"),
            prompts
        );
        Ok(())
    }

    #[test]
    fn overwrite_prompt_child() -> Result<()> {
        let Some(directory) = env::var_os("TEAMTYPEV_TEST_OVERWRITE_DIR") else {
            return Ok(());
        };
        let expected = env::var("TEAMTYPEV_TEST_OVERWRITE_RESULT")?;
        let result = confirm_overwrite(Path::new(&directory));
        if expected == "ok" {
            result?;
        } else {
            assert!(
                result
                    .expect_err("join must be refused")
                    .to_string()
                    .contains(&expected)
            );
        }
        Ok(())
    }

    #[test]
    fn overwrite_confirmation_skips_empty_config_only_and_previously_joined_directories()
    -> Result<()> {
        let dir = tempfile::tempdir()?;
        check_overwrite(dir.path(), "", "ok", false)?;
        std::fs::create_dir(dir.path().join(config::CONFIG_DIR))?;
        std::fs::write(
            dir.path().join(config::CONFIG_DIR).join("config"),
            "configuration",
        )?;
        check_overwrite(dir.path(), "", "ok", false)?;
        std::fs::write(dir.path().join("local.txt"), "keep me")?;
        std::fs::write(join_marker(dir.path()), "")?;
        check_overwrite(dir.path(), "", "ok", false)?;
        assert_eq!(
            std::fs::read_to_string(dir.path().join("local.txt"))?,
            "keep me"
        );
        Ok(())
    }

    #[test]
    fn overwrite_confirmation_requires_explicit_yes_and_never_marks_the_join() -> Result<()> {
        let dir = tempfile::tempdir()?;
        std::fs::create_dir(dir.path().join(config::CONFIG_DIR))?;
        let local = dir.path().join("local.txt");
        std::fs::write(&local, "keep me")?;
        for answer in ["n\n", "\n", "maybe\n", " yes\n"] {
            check_overwrite(dir.path(), answer, "Not joined", true)?;
        }
        check_overwrite(dir.path(), "", "No answer could be read", true)?;
        for answer in ["y\n", "yes\n", "Y\n", "YES\n"] {
            check_overwrite(dir.path(), answer, "ok", true)?;
        }
        assert!(!join_marker(dir.path()).exists());
        assert_eq!(std::fs::read_to_string(local)?, "keep me");
        Ok(())
    }

    #[test]
    fn overwrite_confirmation_protects_git_only_directories() -> Result<()> {
        let dir = tempfile::tempdir()?;
        std::fs::create_dir(dir.path().join(".git"))?;
        check_overwrite(dir.path(), "n\n", "Not joined", true)?;
        check_overwrite(dir.path(), "yes\n", "ok", true)?;
        Ok(())
    }
}
