// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::fmt::Write as _;
use std::fs;
use std::iter::repeat_with;
use std::path::PathBuf;
use std::sync::Once;

use async_trait::async_trait;
pub use nvim_rs::{compat::tokio::Compat, create::tokio::new_child_cmd, rpc::handler::Dummy};
use rand::RngExt;
use teamtypev::daemon::Daemon;
use teamtypev::{document, sandbox};
use tempfile::{TempDir, tempdir};
use tokio::process::{ChildStdin, Command};

use crate::socket::MockSocket;

/// The `teamtypev` of the source as it is now, not one of the system path or of an earlier build:
/// `cargo test -p e2e-tests` alone does not build it, so this does.
///
/// # Panics
///
/// Will panic if it does not build.
pub fn teamtypev_binary() -> &'static str {
    static BUILD: Once = Once::new();
    BUILD.call_once(|| {
        #[expect(clippy::disallowed_methods, reason = "a test starts programs itself")]
        let status = std::process::Command::new(env!("CARGO"))
            .args(["build", "--locked", "--profile", "test", "-p", "teamtypev"])
            // Where `TEAMTYPEV_DEBUG_BINARY` is, whatever folder is set for other builds.
            .args([
                "--target-dir",
                concat!(env!("CARGO_WORKSPACE_DIR"), "/target"),
            ])
            .current_dir(env!("CARGO_WORKSPACE_DIR"))
            .status()
            .expect("cargo runs");
        assert!(status.success(), "teamtypev does not build");
    });
    env!("TEAMTYPEV_DEBUG_BINARY")
}

// TODO: Consider renaming this, to avoid confusion with tokio "actors".
#[async_trait]
pub trait Actor: Send {
    async fn apply_random_delta(&mut self);
    async fn content(&self) -> String;
    /// What tells why it does not have the content that it should.
    async fn logs(&self) -> String;
    //fn wait_for_sync(&self);
    //async fn set_online(&mut self, online: bool);
}

pub struct Neovim {
    pub nvim: nvim_rs::Neovim<Compat<ChildStdin>>,
    buffer: nvim_rs::Buffer<Compat<ChildStdin>>,
    /// Where this one logs.
    state: TempDir,
}

impl Neovim {
    /// # Panics
    ///
    /// Will panic if Neovim cannot be started or if the file cannot be opened.
    pub async fn new(file_path: Option<PathBuf>) -> Self {
        let binary = teamtypev_binary();
        let handler = Dummy::new();
        #[expect(clippy::disallowed_methods, reason = "a test starts programs itself")]
        let mut cmd = Command::new("nvim");
        cmd.arg("--headless");
        cmd.arg("--embed");
        // Use factory defaults, disable user config, plugins, and shada.
        cmd.arg("--clean");
        // Also disable fallback from shada to swap files.
        cmd.arg("-n");
        // Add the local Neovim plugin tree to the plugin path.
        let workspace_root = PathBuf::from(env!("CARGO_WORKSPACE_DIR"));
        let workspace_root = workspace_root.to_string_lossy();
        cmd.arg("-c").arg(format!(
            r#"let &runtimepath="{workspace_root}/nvim-plugin,".&runtimepath"#
        ));
        // Load the Neovim plugin into the instance.
        cmd.arg("-c").arg(format!(
            "source {workspace_root}/nvim-plugin/plugin/teamtypev.lua"
        ));
        // Use binary built for *this* test run, not the system path one
        cmd.env("TEAMTYPEV_BINARY", binary);
        let state = tempdir().expect("a directory for the logs");
        // Neovim puts what the client prints into its LSP log, there.
        cmd.env("XDG_STATE_HOME", state.path());
        cmd.env("TEAMTYPEV_NVIM_LOGFILE", state.path().join("plugin.log"));
        let (nvim, _, _) = new_child_cmd(&mut cmd, handler).await.unwrap();

        // We canonicalize the path here, because on macOS, TempDir gives us paths in /var/, which
        // symlinks to /private/var/. But the paths in the file events are always in /private/var/.
        if let Some(file_path) = file_path {
            let file_path = file_path.canonicalize().unwrap();
            nvim.command(&format!("edit! {}", file_path.display()))
                .await
                .expect("Opening file in nvim failed");
        }

        let buffer = nvim.get_current_buf().await.unwrap();

        Self {
            nvim,
            buffer,
            state,
        }
    }

    /// # Panics
    ///
    /// Will panic if input cannot be sent to Neovim.
    pub async fn input(&self, input: &str) {
        self.nvim
            .input(input)
            .await
            .expect("Failed to send input to Neovim");
    }
}

#[async_trait]
impl Actor for Daemon {
    /// A daemon logs to this program's output.
    async fn logs(&self) -> String {
        String::new()
    }

    async fn apply_random_delta(&mut self) {
        self.document_handle.apply_random_delta().await;
    }

    async fn content(&self) -> String {
        let Some(document::Content::String(string)) = self.document_handle.content().await else {
            panic!("Could not retrieve a string via .content()");
        };
        string
    }
}

/// How much of each log [`Actor::logs`] tells.
const N_LOG_LINES: usize = 100;

#[async_trait]
impl Actor for Neovim {
    async fn apply_random_delta(&mut self) {
        let mut normal_command = String::new();

        let string_components = vec![
            "e".to_string(),
            "ä".to_string(),
            "💚".to_string(),
            "🥕".to_string(),
            "\n".to_string(),
        ];
        let s = random_string(rand_usize_inclusive(1, 5), &string_components);

        let components = vec![
            "h".to_string(),
            "j".to_string(),
            "k".to_string(),
            "l".to_string(),
            "gg".to_string(),
            "G".to_string(),
            "$".to_string(),
            "^".to_string(),
            "x".to_string(),
            "vllld".to_string(),
            "Vjjjd".to_string(),
            "rü".to_string(),
            "dd".to_string(),
            "J".to_string(),
            format!("i{}", s),
            format!("jjI{}", s),
            format!("o{}", s),
            format!("O{}", s),
            format!("A{}", s),
            format!("I{}", s),
        ];

        normal_command.push_str(&random_string(rand_usize_inclusive(1, 2), &components));

        self.nvim
            .command(&format!(r#"silent! execute "normal {normal_command}""#))
            //.input(&normal_command)
            .await
            .expect("Failed to send input to Neovim");
    }

    /// Its messages, what its client printed, and what the plugin logged.
    async fn logs(&self) -> String {
        let messages = self.nvim.command_output("messages").await;
        let mut logs = format!("messages:\n{}\n", messages.unwrap_or_default());
        for name in ["nvim/lsp.log", "plugin.log"] {
            let log = fs::read(self.state.path().join(name)).unwrap_or_default();
            let log = String::from_utf8_lossy(&log);
            let lines: Vec<&str> = log.lines().collect();
            let n_first = lines.len().min(N_LOG_LINES);
            let last = &lines[n_first.max(lines.len().saturating_sub(N_LOG_LINES))..];
            let (first, last) = (lines[..n_first].join("\n"), last.join("\n"));
            let n = lines.len();
            // Writing into a `String` does not fail.
            let _ = writeln!(
                logs,
                "{name}, {n} lines, the first:\n{first}\nthe last:\n{last}"
            );
        }
        logs
    }

    async fn content(&self) -> String {
        let mut content = self
            .buffer
            .get_lines(0, -1, false)
            .await
            .unwrap()
            .join("\n");
        if self
            .nvim
            .command_output("set eol?")
            .await
            .expect("Failed to get value of eol")
            .trim()
            == "endofline"
        {
            content.push('\n');
        }
        content
    }

    /*
    async fn apply_delta(&mut self, _delta: TextDelta) {
        // TODO: Actually apply the delta.
        self.buffer
            .set_text(0, 0, 0, 0, vec!["!".into()])
            .await
            .unwrap();
    }*/
}

fn random_string(length: usize, components: &[String]) -> String {
    repeat_with(|| components[rand_usize_inclusive(0, components.len() - 1)].clone())
        .take(length)
        .collect::<String>()
}

fn rand_usize_inclusive(start: usize, end: usize) -> usize {
    if start == end {
        start
    } else {
        rand::rng().random_range(start..=end)
    }
}

impl Neovim {
    // The caller should store the TempDir, so that it is not garbage collected.
    pub async fn new_teamtypev_enabled(
        initial_content: &str,
    ) -> (Self, PathBuf, MockSocket, TempDir) {
        let dir = tempdir().expect("Failed to create temp directory");
        let dir_path = dir.path();
        let teamtypev_dir = dir_path.join(".teamtypev");
        let file_path = dir_path.join("test");
        let socket_path = teamtypev_dir.clone().join("socket");

        sandbox::create_dir(dir_path, &teamtypev_dir).unwrap();

        sandbox::write_file(dir_path, &file_path, initial_content.as_bytes())
            .expect("Failed to write initial file content");

        let canonicalized_file_path = fs::canonicalize(&file_path).expect("Could not canonicalize");

        let socket = MockSocket::new(&socket_path);

        (
            Self::new(Some(canonicalized_file_path.clone())).await,
            canonicalized_file_path,
            socket,
            dir,
        )
    }
}
