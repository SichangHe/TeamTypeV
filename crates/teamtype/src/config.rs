// SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 axelmartensson <axel.martensson@hotmail.com>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Data structures and helper methods around influencing the configuration of the application.

use std::path::{Path, PathBuf};

use anyhow::bail;
use anyhow::{Context, Result};
use git2::{Config as GitConfig, ConfigLevel, Error as GitError, Repository};
use ini::{Ini, Properties};
use tracing::info;

use crate::sandbox;
use crate::wormhole::get_secret_address_from_wormhole;

pub const DOC_FILE: &str = "doc";
/// In a directory that joined a sharer: the files here share a history with the sharer's, so
/// joining again merges them and does not ask. Written once the histories were compared.
pub const JOINED_MARKER: &str = ".teamtypev/joined";
pub const DEFAULT_SOCKET_NAME: &str = "socket";
// 🧑 "Treat us as a separate project. We can do it differently to the dot files, etc. too"
pub const CONFIG_DIR: &str = ".teamtypev";
pub const CONFIG_FILE: &str = "config";
pub const BOOKMARK_FILE: &str = "bookmark";

const EMIT_JOIN_CODE_DEFAULT: bool = true;
const EMIT_SECRET_ADDRESS_DEFAULT: bool = false;
// TODO: Generate a random funny name.
const USERNAME_FALLBACK: &str = "Anonymous";

#[derive(Clone, Debug)]
pub enum Peer {
    SecretAddress(String),
    JoinCode(String),
}

#[derive(Clone, Default, Debug)]
#[must_use]
pub struct AppConfig {
    pub base_dir: PathBuf,
    pub peer: Option<Peer>,
    pub emit_join_code: bool,
    pub emit_secret_address: bool,
    pub magic_wormhole_relay: Option<String>,
    pub iroh_relay: Option<String>,
    pub iroh_dns_domain: Option<String>,
    pub iroh_pkarr_relay: Option<String>,
    pub username: Option<String>,
    /// A local TCP port that guests can reach with `teamtypev tunnel`.
    pub forward_port: Option<u16>,
    /// What guests may commit as in forwarded Git commands (sharer only).
    pub git_identities: crate::git_identity::Policy,
    /// About how many bytes may wait for an editor that does not read. Default:
    /// `outbox::MAX_WAITING_BYTES`; tests set less.
    pub max_waiting_bytes: Option<usize>,
}

impl AppConfig {
    // Merges the app config from file with the CLI app config by taking the "superset" of them.
    //
    // It depends on the attribute how we're merging it:
    // - For strings, the CLI app config attribute has precedence.
    // - For booleans, if a value deviates from the default, it "wins".
    // - The `base_dir` will be taken from the CLI app config.
    pub fn from_config_file_and_cli(app_config_cli: Self) -> Self {
        let base_dir = app_config_cli.base_dir;
        let config_file = base_dir.join(CONFIG_DIR).join(CONFIG_FILE);
        let empty_properties_section = Properties::new();
        let conf;
        let general_section = if config_file.exists() {
            conf = Ini::load_from_file(config_file)
                .expect("Could not access config file, even though it exists");
            conf.general_section()
        } else {
            &empty_properties_section
        };

        // we do the computation of username before initializing the struct, because we need to
        // reference base_dir, which gets moved during the initialization of the struct
        let username = get_username(app_config_cli.username, &base_dir, general_section);
        Self {
            // TODO: extract all the other fields to its own struct, s.t. we don't have to work
            // around the fact that base_dir won't ever be in the config file.
            base_dir,
            peer: app_config_cli.peer.or_else(|| {
                general_section
                    .get("peer")
                    .map(|p| Peer::SecretAddress(p.to_string()))
            }),
            emit_join_code: app_config_cli.emit_join_code
                && general_section
                    .get("emit_join_code")
                    .map_or(EMIT_JOIN_CODE_DEFAULT, |ejc| {
                        ejc.parse()
                            .expect("Failed to parse config parameter `emit_join_code` as bool")
                    }),
            emit_secret_address: app_config_cli.emit_secret_address
                || general_section.get("emit_secret_address").map_or(
                    EMIT_SECRET_ADDRESS_DEFAULT,
                    |esa| {
                        esa.parse().expect(
                            "Failed to parse config parameter `emit_secret_address` as bool",
                        )
                    },
                ),
            magic_wormhole_relay: app_config_cli.magic_wormhole_relay.or_else(|| {
                general_section
                    .get("magic_wormhole_relay")
                    .map(ToString::to_string)
            }),
            iroh_relay: app_config_cli
                .iroh_relay
                .or_else(|| general_section.get("iroh_relay").map(ToString::to_string)),
            iroh_dns_domain: app_config_cli.iroh_dns_domain.or_else(|| {
                general_section
                    .get("iroh_dns_domain")
                    .map(ToString::to_string)
            }),
            iroh_pkarr_relay: app_config_cli.iroh_pkarr_relay.or_else(|| {
                general_section
                    .get("iroh_pkarr_relay")
                    .map(ToString::to_string)
            }),
            username: Some(username),
            forward_port: app_config_cli.forward_port,
            max_waiting_bytes: app_config_cli.max_waiting_bytes,
            git_identities: app_config_cli.git_identities,
        }
    }

    fn config_file(&self) -> PathBuf {
        self.base_dir.join(CONFIG_DIR).join(CONFIG_FILE)
    }

    /// If we have a join code, try to use that and overwrite the config file.
    /// If we don't have a join code, try to use the configured peer.
    /// Otherwise, fail.
    pub async fn resolve_peer(self) -> Result<Self> {
        let mut result = self.clone();
        let peer = match self.peer {
            Some(Peer::JoinCode(ref join_code)) => {
                let secret_address =
                    get_secret_address_from_wormhole(join_code, self.magic_wormhole_relay.clone())
                        .await
                        .with_context(|| {
                            format!(
                                "Joining with the code '{join_code}' failed. A code works once, and only while the sharer's `teamtypev share` runs: check it for typos, or ask the sharer for the code shown now. If the cause below names the network, check your connection"
                            )
                        })?;
                info!(
                    "The join code worked. From now on, `teamtypev join` without a code reconnects to this sharer from this directory; .teamtypev/config now holds the sharer's address."
                );
                store_peer_in_config(&self.base_dir, &self.config_file(), &secret_address)?;
                Peer::SecretAddress(secret_address)
            }
            Some(Peer::SecretAddress(secret_address)) => {
                info!("Reconnecting to the sharer this directory joined last.");
                Peer::SecretAddress(secret_address)
            }
            None => {
                bail!(
                    "No join code given, and this directory has not joined anyone before. Ask the sharer for the code that `teamtypev share` prints, then run `teamtypev join CODE`. (A sharer's secret address works too: put `peer=ADDRESS` in .teamtypev/config.)"
                );
            }
        };
        result.peer = Some(peer);
        Ok(result)
    }

    #[must_use]
    pub const fn is_host(&self) -> bool {
        self.peer.is_none()
    }
}

/// Stores the sharer's address in the config file, keeping every other setting in it.
pub fn store_peer_in_config(directory: &Path, config_file: &Path, peer: &str) -> Result<()> {
    let existing = match sandbox::read_file(directory, config_file) {
        Ok(bytes) => String::from_utf8_lossy(&bytes).into_owned(),
        Err(error) if sandbox::is_not_found(&error) => String::new(),
        Err(error) => return Err(error.context("Failed to read the config file")),
    };
    sandbox::write_file(
        directory,
        config_file,
        with_peer(&existing, peer).as_bytes(),
    )
    .context("Failed to write to config file")
}

/// The config file's text with `peer` as the sharer's address: any address it had is replaced,
/// and every other line (settings, comments, sections) is kept as it is.
fn with_peer(existing: &str, peer: &str) -> String {
    let mut text = format!("peer={peer}\n");
    // Settings above the first section header are the general ones, where `peer` lives.
    let mut general = true;
    for line in existing.lines() {
        let trimmed = line.trim_start();
        general &= !trimmed.starts_with('[');
        let sets_peer = trimmed
            .split_once(['=', ':'])
            .is_some_and(|(key, _)| key.trim() == "peer");
        if general && sets_peer {
            continue;
        }
        text.push_str(line);
        text.push('\n');
    }
    text
}

#[must_use]
pub fn has_git_remote(path: &Path) -> bool {
    if let Ok(repo) = find_git_repo(path)
        && let Ok(remotes) = repo.remotes()
    {
        return !remotes.is_empty();
    }
    false
}

#[must_use]
fn teamtypev_directory_should_be_ignored_but_isnt(path: &Path) -> bool {
    if let Ok(repo) = find_git_repo(path) {
        let teamtypev_dir = path.join(CONFIG_DIR);
        return !repo
            .is_path_ignored(teamtypev_dir)
            .expect("Should have been able to determine ignore state of path");
    }
    false
}

/// Test if the local Git config has *any* user config.
pub fn has_local_user_config(base_dir: &Path) -> Result<bool> {
    let snapshot = find_git_repo(base_dir)?.config()?.snapshot()?;
    let mut entries = snapshot.entries(Some("user\\."))?;
    while let Some(Ok(entry)) = entries.next() {
        match entry.level() {
            ConfigLevel::Local | ConfigLevel::Worktree | ConfigLevel::App => return Ok(true),
            _ => {}
        }
    }
    Ok(false)
}

fn get_username(
    app_config_cli_username: Option<String>,
    base_dir: &Path,
    general_section: &Properties,
) -> String {
    app_config_cli_username
        .map(get_username_from_cli)
        .or_else(|| get_username_from_config_file(general_section))
        .or_else(|| get_username_from_git(base_dir))
        .unwrap_or_else(get_username_from_fallback_value)
}

fn get_username_from_cli(username: String) -> String {
    info!("Others see the name '{username}' next to your cursor.");
    username
}

fn get_username_from_config_file(general_section: &Properties) -> Option<String> {
    general_section
        .get("username")
        .map(ToString::to_string)
        .map(|username| {
            info!(
                "Others see the name '{username}' next to your cursor (from `.teamtypev/config`)."
            );
            username
        })
}

fn get_username_from_git(base_dir: &Path) -> Option<String> {
    let username = get_git_username(base_dir);
    if let Some(ref username) = username {
        info!(
            "Others see the name '{username}' next to your cursor (your Git username; choose another with `--username NAME`)."
        );
    }
    username
}

fn get_username_from_fallback_value() -> String {
    let username = USERNAME_FALLBACK.to_string();
    info!(
        "Others see the name '{username}' next to your cursor (choose your own with `--username NAME`)."
    );
    username
}

#[must_use]
pub fn get_git_username(base_dir: &Path) -> Option<String> {
    local_git_username(base_dir)
        .or_else(|_| global_git_username())
        .ok()
        .filter(|username| !username.is_empty()) // If the username is empty, return None. This can
    // happen if Git is installed, but no username is
    // set on any level of Git configuration.
}

fn local_git_username(base_dir: &Path) -> Result<String> {
    Ok(find_git_repo(base_dir)?
        .config()?
        .snapshot()?
        .get_str("user.name")?
        .to_string())
}

fn global_git_username() -> Result<String> {
    Ok(GitConfig::open_default()?
        .snapshot()?
        .get_str("user.name")?
        .to_string())
}

/// Files that the Git repository at `base_dir` tracks, even if they are ignored.
#[must_use]
pub fn git_tracked_files(base_dir: &Path) -> Vec<PathBuf> {
    let Ok(index) = Repository::open(base_dir).and_then(|repo| repo.index()) else {
        return vec![];
    };
    index
        .iter()
        .filter_map(|entry| {
            std::str::from_utf8(&entry.path)
                .ok()
                .map(|p| base_dir.join(p))
        })
        .filter(|path| path.is_file())
        .collect()
}

fn find_git_repo(path: &Path) -> Result<Repository, GitError> {
    Repository::discover(path)
}

fn add_teamtypev_to_local_gitignore(directory: &Path) -> Result<()> {
    let mut ignore_file_path = directory.join(CONFIG_DIR);
    ignore_file_path.push(".gitignore");

    // It's very unlikely that .teamtypev/.gitignore will already contain something, but let's
    // still append.
    let bytes_in = sandbox::read_file(directory, &ignore_file_path).unwrap_or_default();
    // TODO: use String::from_utf8
    let mut content = std::str::from_utf8(&bytes_in)?.to_string();

    if !content.is_empty() && !content.ends_with('\n') {
        content.push('\n');
    }
    content.push_str("/*\n");
    let bytes_out = content.as_bytes();
    sandbox::write_file(directory, &ignore_file_path, bytes_out)?;

    Ok(())
}

/// Keeps local TeamTypeV state out of Git on both sharers and joiners.
pub fn ensure_teamtypev_is_ignored(directory: &Path) -> Result<()> {
    let ignore_file = directory.join(CONFIG_DIR).join(".gitignore");
    if !ignore_file.exists() || teamtypev_directory_should_be_ignored_but_isnt(directory) {
        add_teamtypev_to_local_gitignore(directory)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Joining with a code stores the sharer's address. The name the user set for themselves,
    /// and every other setting and comment, stay; an address stored before is replaced.
    #[test]
    fn storing_the_peer_keeps_the_other_settings() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let config_file = dir.path().join(CONFIG_DIR).join(CONFIG_FILE);
        sandbox::create_dir(dir.path(), &dir.path().join(CONFIG_DIR))?;
        std::fs::write(
            &config_file,
            "# mine\nusername=ada\npeer = old\nemit_join_code=false\n[extra]\npeer=kept\n",
        )?;
        for address in ["first", "second"] {
            store_peer_in_config(dir.path(), &config_file, address)?;
            let config = AppConfig::from_config_file_and_cli(AppConfig {
                base_dir: dir.path().to_path_buf(),
                emit_join_code: true,
                ..Default::default()
            });
            assert!(matches!(&config.peer, Some(Peer::SecretAddress(stored)) if stored == address));
            assert_eq!(config.username.as_deref(), Some("ada"));
            assert!(!config.emit_join_code);
            assert_eq!(
                std::fs::read_to_string(&config_file)?,
                format!(
                    "peer={address}\n# mine\nusername=ada\nemit_join_code=false\n[extra]\npeer=kept\n"
                )
            );
        }
        Ok(())
    }

    /// A directory that has no config file yet gets one that holds the address.
    #[test]
    fn storing_the_peer_creates_the_config_file() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let config_file = dir.path().join(CONFIG_DIR).join(CONFIG_FILE);
        store_peer_in_config(dir.path(), &config_file, "address")?;
        assert_eq!(std::fs::read_to_string(&config_file)?, "peer=address\n");
        Ok(())
    }
}
