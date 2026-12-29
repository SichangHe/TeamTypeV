// SPDX-FileCopyrightText: 2026 Sichang He
// SPDX-License-Identifier: AGPL-3.0-or-later

//! The only place that starts a program. Clippy refuses it elsewhere (`disallowed-methods` in
//! `clippy.toml`): in an activated shell `git` on the PATH is `teamtypev git`, so a place that
//! starts `git` by name would start itself without end.

#![expect(
    clippy::disallowed_methods,
    reason = "every other module starts programs through this one"
)]

use std::ffi::OsString;
use std::os::unix::ffi::OsStrExt as _;
use std::os::unix::fs::PermissionsExt as _;
use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context as _, Result};
use portable_pty::CommandBuilder;

/// The real Git, never the wrapper that joining puts in `.teamtypev/bin`.
fn git_program() -> Result<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .filter(|path| !path.ends_with(".teamtypev/bin") && !path.ends_with(".teamtype/bin"))
        .map(|path| path.join("git"))
        .filter_map(|path| path.canonicalize().ok())
        .find(|path| {
            std::fs::metadata(path)
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
        .context("Git is not installed on the sharer")
}

/// Git with this process's environment.
pub fn git() -> Result<Command> {
    Ok(Command::new(git_program()?))
}

/// Git for a request from a peer: in a process group of its own, without this process's `GIT_*`
/// variables.
pub fn forwarded_git() -> Result<tokio::process::Command> {
    let mut command = tokio::process::Command::from(git()?);
    command.process_group(0);
    for key in git_variables() {
        command.env_remove(key);
    }
    Ok(command)
}

/// As [`forwarded_git`], for a pseudo-terminal, which gives it a session of its own.
pub fn forwarded_git_in_terminal() -> Result<CommandBuilder> {
    let mut command = CommandBuilder::new(git_program()?);
    for key in git_variables() {
        command.env_remove(key);
    }
    Ok(command)
}

fn git_variables() -> impl Iterator<Item = OsString> {
    std::env::vars_os()
        .map(|(key, _)| key)
        .filter(|key| key.as_bytes().starts_with(b"GIT_"))
}

/// `lsof`, which tells who has a file open. The one of macOS, wherever the PATH leads.
pub fn lsof() -> Command {
    let in_macos = "/usr/sbin/lsof";
    let is_there = std::path::Path::new(in_macos).exists();
    Command::new(if is_there { in_macos } else { "lsof" })
}

/// `sysctl` of macOS, which tells about the system.
pub fn sysctl() -> Command {
    Command::new("/usr/sbin/sysctl")
}

/// `stty`, which reads and changes the terminal on its standard input.
pub fn stty() -> Command {
    Command::new("stty")
}

/// Whether we were started to outlive the terminal, as by `nohup`: a handler would undo that.
/// Reading our own signal settings needs unsafe code, but a child inherits an ignored signal, so
/// a shell that sends itself one survives only then.
pub async fn hangup_is_ignored() -> bool {
    tokio::process::Command::new("/bin/sh")
        .args(["-c", "kill -HUP $$"])
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .await
        .is_ok_and(|status| status.success())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn git_program_skips_both_projects_wrappers() -> Result<()> {
        if let Some(expected) = std::env::var_os("TEAMTYPEV_TEST_REAL_GIT") {
            assert_eq!(git_program()?, PathBuf::from(expected));
            let identity = crate::git_identity::from_local_git_config(Path::new("/"));
            assert_eq!(identity.context("identity")?.name, "Ada");
            return Ok(());
        }
        let real_git = git_program()?;
        let root = tempfile::tempdir()?;
        let mut paths = Vec::new();
        for name in [".teamtype", ".teamtypev"] {
            let bin = root.path().join(name).join("bin");
            std::fs::create_dir_all(&bin)?;
            std::fs::write(bin.join("git"), "#!/bin/sh\nexit 1\n")?;
            std::fs::set_permissions(bin.join("git"), std::fs::Permissions::from_mode(0o755))?;
            paths.push(bin);
        }
        let config = root.path().join("gitconfig");
        std::fs::write(&config, "[user]\nname = Ada\nemail = ada@example.org\n")?;
        paths.push(real_git.parent().context("Git's directory")?.to_path_buf());
        let status = Command::new(std::env::current_exe()?)
            .args([
                "--exact",
                "exec::tests::git_program_skips_both_projects_wrappers",
            ])
            .env("PATH", std::env::join_paths(paths)?)
            .env("TEAMTYPEV_TEST_REAL_GIT", real_git)
            .env("GIT_CONFIG_GLOBAL", config)
            .status()?;
        assert!(status.success());
        Ok(())
    }
}
