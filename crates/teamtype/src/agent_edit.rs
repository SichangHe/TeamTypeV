// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! One guarded edit sent to the running daemon as a short-lived editor.
//!
//! Going through the daemon instead of the file on disk matters because the daemon ignores disk
//! changes to a file that an editor has open.

use std::io::Write;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};
use std::time::Duration;

use anyhow::{Context, Result, bail};
use futures::{SinkExt, StreamExt};
use serde_json::Value;
use teamtypev::editor_protocol::{EditorProtocolMessageFromEditor, IncomingMessage};
use teamtypev::jsonrpc_forwarder::{JSONRPCForwarder, UnixJSONRPCForwarder};
use teamtypev::path::AbsolutePath;
use teamtypev::types::{EditorTextDelta, EditorTextOp, TextDelta};
use tokio::sync::watch;

use crate::agent_core::{self, Act, Exchange, Find, Msg};

const OPEN_ID: usize = 1;
const BARRIER_ID: usize = 2;
const EDIT_ID: usize = 3;
const TIMEOUT: Duration = Duration::from_secs(30);

#[derive(Clone, Copy)]
enum Delivery {
    Unsent,
    Pending,
    Accepted,
    Rejected,
}

/// Dropping a submitted request cannot cancel the daemon's edit. Keep polling the
/// same exchange after the warning so a late reply can still confirm the edit.
async fn await_confirmation(
    delivery: &watch::Receiver<Delivery>,
    exchange: impl Future<Output = Result<()>> + Send,
    timeout: Duration,
) -> Result<()> {
    tokio::pin!(exchange);
    let result = match tokio::time::timeout(timeout, &mut exchange).await {
        Ok(result) => result,
        Err(_) if matches!(*delivery.borrow(), Delivery::Unsent) => {
            bail!("Daemon did not answer in time. No edit was sent.")
        }
        Err(_) => {
            eprintln!(
                "Still waiting for confirmation. Interrupting will not cancel the edit. Do not retry."
            );
            exchange.await
        }
    };
    let phase = *delivery.borrow();
    match phase {
        Delivery::Unsent | Delivery::Rejected => result,
        Delivery::Pending => result.context(
            "Edit outcome unknown. It may still apply. Check the shared text before retrying.",
        ),
        Delivery::Accepted => result.context(
            "Daemon accepted the edit but did not confirm closing the file. Do not resend the edit.",
        ),
    }
}

/// The single replacement that turns `expected` into `replacement`, or `None` if they are equal.
/// The daemon accepts at most one operation per edit, so the common prefix and suffix are kept and
/// the middle is replaced; concurrent edits outside the middle then merge instead of being lost.
/// The choice of middle is the verified `agent_core::single_op`.
fn single_op(expected: &str, replacement: &str) -> Result<Option<EditorTextOp>> {
    let old: Vec<char> = expected.chars().collect();
    let new: Vec<char> = replacement.chars().collect();
    let Some((n_prefix, n_deleted, n_suffix)) = agent_core::single_op(&old, &new) else {
        return Ok(None);
    };
    let inserted: String = new[n_prefix..new.len() - n_suffix].iter().collect();
    let mut delta = TextDelta::default();
    delta.retain(n_prefix);
    if n_deleted > 0 {
        delta.delete(n_deleted);
    } else {
        delta.insert(&inserted);
    }
    if n_deleted == 0 || inserted.is_empty() {
        delta = delta.whole_lines(expected);
    }
    let mut op = EditorTextDelta::try_from_delta(delta, expected)?
        .0
        .pop()
        .context("Delta produced no operation")?;
    if n_deleted > 0 {
        op.replacement = inserted;
    }
    Ok(Some(op))
}

/// `replace_once`, or `new` itself when there is no `old`.
fn replace_in(current: &str, old: Option<&str>, new: &str) -> Result<String> {
    old.map_or_else(|| Ok(new.to_owned()), |old| replace_once(current, old, new))
}

/// `current` with its only occurrence of `old` replaced by `new`; the decision is the verified
/// `agent_core::find_once`.
fn replace_once(current: &str, old: &str, new: &str) -> Result<String> {
    let text: Vec<char> = current.chars().collect();
    let pat: Vec<char> = old.chars().collect();
    match agent_core::find_once(&text, &pat) {
        Find::Once(at) => {
            let ins: Vec<char> = new.chars().collect();
            Ok(agent_core::splice_vec(&text, at, pat.len(), &ins)
                .into_iter()
                .collect())
        }
        Find::Empty => bail!("Agent edit rejected: the text to replace is empty"),
        Find::Missing => bail!(
            "Agent edit rejected: the text to replace is not in the file; it may have changed, so read it again"
        ),
        Find::Many(n) => bail!(
            "Agent edit rejected: the text to replace occurs {n} times; include more context to make it unique"
        ),
    }
}

// 🧑 "support an agent command line tool whose edits cannot be silently overwritten by editor edits"
// 🧑 "make sure this actually works and that agents cannot overwrite editor changes"
/// Replaces the only occurrence of `old` in `file` with `new`, returning the agent's post-edit
/// view for its snapshot. A lost reply after submission leaves the outcome uncertain.
///
/// The edit is computed from the file's current content on disk, which the daemon writes, so a
/// stale snapshot held by the caller cannot revert other people's changes. The daemon then opens
/// the file with that content and answers with an edit only if its own content differs; a cursor
/// request without ranges follows as a barrier: its response arrives after any such edit. Edits
/// by others that arrive after the barrier are merged by the daemon like concurrent edits between
/// editors.
pub async fn run(directory: &Path, file: &Path, old: &str, new: &str) -> Result<String> {
    run_replacing(directory, file, Some(old), new).await
}

/// Makes `file` hold exactly `text`, as one edit that keeps what others changed outside the part
/// that differs. For restoring an earlier version. Fails like `run` without a running daemon.
pub async fn restore(directory: &Path, file: &Path, text: &str) -> Result<String> {
    run_replacing(directory, file, None, text).await
}

/// `old` is the only text replaced, or the whole text when `None`.
async fn run_replacing(
    directory: &Path,
    file: &Path,
    old: Option<&str>,
    new: &str,
) -> Result<String> {
    let path = directory.join(file);
    // The daemon would create a missing file with `expected` as its content.
    if !path.is_file() {
        bail!("Agent edit rejected: {} is not a file", path.display());
    }
    let expected = String::from_utf8(teamtypev::sandbox::read_file(directory, &path)?)
        .with_context(|| format!("Could not read {}", path.display()))?;
    let replacement = replace_in(&expected, old, new)?;
    if single_op(&expected, &replacement)?.is_none() {
        return Ok(replacement);
    }
    let uri = AbsolutePath::try_from(path)?.to_file_uri().to_string();
    let (updates, delivery) = watch::channel(Delivery::Unsent);
    await_confirmation(
        &delivery,
        exchange(directory, uri, expected, old, new, &updates),
        TIMEOUT,
    )
    .await?;
    Ok(replacement)
}

async fn exchange(
    directory: &Path,
    uri: String,
    disk: String,
    old: Option<&str>,
    new: &str,
    delivery: &watch::Sender<Delivery>,
) -> Result<()> {
    let (mut from_daemon, mut to_daemon) = UnixJSONRPCForwarder {}
        .connect_stream(directory)
        .await
        .context("Agent edit needs a running daemon (`teamtypev share` or `teamtypev join`)")?;
    let requests = [
        (
            OPEN_ID,
            EditorProtocolMessageFromEditor::Open {
                uri: uri.clone(),
                content: disk.clone(),
                saves_file: false,
                daemon_writes: true,
                session: None,
                version: None,
            },
        ),
        (
            BARRIER_ID,
            EditorProtocolMessageFromEditor::Cursor {
                uri: uri.clone(),
                ranges: vec![],
            },
        ),
    ];
    for (id, payload) in requests {
        let request = IncomingMessage::Request {
            id: id.into(),
            payload,
        };
        to_daemon.send(serde_json::to_string(&request)?).await?;
    }
    // The text the daemon holds, as this connection learns it: the disk's text plus every edit
    // the daemon sent before the barrier. It differs from the disk while file writes wait (for
    // example during a forwarded Git command) or when another participant edits at this moment.
    // The edit is computed against that text and sent as an editor that has seen those edits, so
    // nothing the daemon holds is overwritten.
    let mut daemon_text = disk.clone();
    let mut state = Exchange {
        seen: 0,
        edit_sent: false,
    };
    let close = |uri: &str, id: usize| {
        serde_json::to_string(&IncomingMessage::Request {
            id: id.into(),
            payload: EditorProtocolMessageFromEditor::Close {
                uri: uri.to_owned(),
            },
        })
    };
    while let Some(line) = from_daemon.next().await {
        let message: Value = serde_json::from_str(&line?)?;
        if let Some(error) = message.get("error") {
            if message["id"] == EDIT_ID + 1 {
                bail!("Daemon rejected closing the file: {error}");
            }
            if message["id"] == EDIT_ID {
                delivery.send_replace(Delivery::Rejected);
            }
            bail!("Agent edit rejected: {error}");
        }
        // The transitions are the verified `agent_core::step`.
        let msg = if message["method"] == "edit" && message["params"]["uri"] == uri.as_str() {
            Msg::DaemonEdit
        } else if message["id"] == BARRIER_ID {
            Msg::Barrier
        } else if message["id"] == EDIT_ID {
            Msg::EditAck
        } else if message["id"] == EDIT_ID + 1 {
            Msg::CloseAck
        } else {
            Msg::Other
        };
        let (next_state, act) = agent_core::step(&state, &msg);
        state = next_state;
        match act {
            Act::Apply => {
                let delta = serde_json::from_value::<EditorTextDelta>(
                    message["params"]["delta"].clone(),
                )
                .context("Agent edit rejected: the daemon sent an edit that cannot be read")?;
                let Some(next) = apply_editor_delta(&daemon_text, &delta) else {
                    bail!(
                        "Agent edit rejected: the daemon sent an edit that does not fit its text of the file ({} characters)",
                        daemon_text.chars().count()
                    );
                };
                daemon_text = next;
            }
            Act::SendEdit => {
                let replacement = replace_in(&daemon_text, old, new).map_err(|error| {
                    anyhow::anyhow!(
                        "{error:#}; the text on disk had it, but the daemon's text of the file differs from the disk's, {}. {DAEMON_BEHIND}",
                        first_difference(&disk, &daemon_text),
                    )
                })?;
                let Some(op) = single_op(&daemon_text, &replacement)? else {
                    // The daemon's text already has the replacement.
                    delivery.send_replace(Delivery::Accepted);
                    to_daemon.send(close(&uri, EDIT_ID + 1)?).await?;
                    continue;
                };
                let edit = IncomingMessage::Request {
                    id: EDIT_ID.into(),
                    payload: EditorProtocolMessageFromEditor::Edit {
                        uri: uri.clone(),
                        revision: state.seen,
                        delta: EditorTextDelta(vec![op]),
                        session: None,
                        n: None,
                    },
                };
                let request = serde_json::to_string(&edit)?;
                delivery.send_replace(Delivery::Pending);
                to_daemon.send(request).await?;
            }
            Act::SendClose => {
                delivery.send_replace(Delivery::Accepted);
                to_daemon.send(close(&uri, EDIT_ID + 1)?).await?;
            }
            // The daemon writes the file to disk when it handles the close.
            Act::Done => return Ok(()),
            Act::Ignore => {}
            Act::Overflow => bail!("Agent edit rejected: too many daemon edits"),
        }
    }
    bail!("Daemon closed the connection before confirming the agent edit")
}

const DAEMON_BEHIND: &str = "Known causes: the file changed on disk a moment ago and the daemon has not read it yet; a Git command forwarded through TeamTypeV is running on the sharer (file writes wait until it ends, and a pager left open keeps it running); another participant edited the file just now. Read the file again and retry.";

/// `text` after the daemon's edit, whose ranges all refer to `text`, or `None` if it does not fit.
fn apply_editor_delta(text: &str, delta: &EditorTextDelta) -> Option<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut ops = vec![];
    for op in &delta.0 {
        let (start, len) = op.range.as_relative(text).ok()?;
        ops.push(agent_core::Op {
            start,
            len,
            ins: op.replacement.chars().collect(),
        });
    }
    ops.sort_by_key(|op| op.start);
    agent_core::apply_ops(&chars, &ops).map(|out| out.into_iter().collect())
}

/// Where `disk` and `daemon` first differ, with a few characters of each.
fn first_difference(disk: &str, daemon: &str) -> String {
    let common = disk
        .chars()
        .zip(daemon.chars())
        .take_while(|(a, b)| a == b)
        .count();
    let line = disk.chars().take(common).filter(|c| *c == '\n').count() + 1;
    let column = disk
        .chars()
        .take(common)
        .collect::<String>()
        .rsplit('\n')
        .next()
        .map_or(0, |last| last.chars().count())
        + 1;
    let snippet = |text: &str| -> String {
        let snippet: String = text.chars().skip(common).take(40).collect();
        format!("{snippet:?}")
    };
    format!(
        "first difference at line {line}, column {column}: the disk has {} there, the daemon has {} (disk {} characters, daemon {})",
        snippet(disk),
        snippet(daemon),
        disk.chars().count(),
        daemon.chars().count()
    )
}

/// Where `agent`'s snapshot of `file` is kept: the content it last read or wrote.
fn snapshot_root(directory: &Path, agent: &str) -> Result<PathBuf> {
    if !matches!(
        Path::new(agent).components().next(),
        Some(Component::Normal(_))
    ) || Path::new(agent).file_name() != Some(std::ffi::OsStr::new(agent))
    {
        bail!("Agent name must be one path component");
    }
    let legacy = directory.join(".teamtypev/agent-snapshots");
    if teamtypev::sandbox::exists(directory, &legacy)? {
        if std::fs::symlink_metadata(&legacy)?.file_type().is_symlink() {
            bail!("Legacy snapshot root must not be a symlink");
        }
        std::fs::set_permissions(&legacy, std::fs::Permissions::from_mode(0o700))?;
    }
    let root = directory.join(".teamtypev/agent-snapshots-v2");
    let agent_root = root.join(agent);
    // Only TeamTypeV directories hold snapshots; never create `.teamtypev` as a side effect.
    if !directory.join(".teamtypev").is_dir() {
        bail!(
            "{} is not a TeamTypeV directory (no .teamtypev); run agent commands inside a shared directory",
            directory.display()
        );
    }
    for path in [&root, &agent_root] {
        match std::fs::DirBuilder::new().mode(0o700).create(path) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error.into()),
        }
        let metadata = std::fs::symlink_metadata(path)?;
        if !metadata.is_dir() {
            bail!("Snapshot directories must not be symlinks or regular files");
        }
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700))?;
    }
    Ok(agent_root)
}

fn snapshot_path(directory: &Path, agent: &str, file: &Path) -> Result<PathBuf> {
    if file.as_os_str().is_empty()
        || !file
            .components()
            .all(|part| matches!(part, Component::Normal(_)))
    {
        bail!("Snapshot file must be a relative path without parent components");
    }
    let name = file.to_str().context("Snapshot path is not UTF-8")?;
    Ok(snapshot_root(directory, agent)?.join(blake3::hash(name.as_bytes()).to_hex().as_str()))
}

/// Checks the snapshot destination before attempting an edit.
pub fn prepare_snapshot(directory: &Path, agent: &str, file: &Path) -> Result<()> {
    let snapshot = snapshot_path(directory, agent, file)?;
    if std::fs::symlink_metadata(&snapshot).is_ok_and(|metadata| !metadata.is_file()) {
        bail!("Snapshot destination must be a regular file in its agent directory");
    }
    match load_snapshot(&snapshot) {
        Ok((saved_file, _)) if saved_file != file => bail!("Snapshot path collision"),
        Ok(_) => Ok(()),
        Err(error)
            if error
                .downcast_ref::<std::io::Error>()
                .is_some_and(|error| error.kind() == std::io::ErrorKind::NotFound) =>
        {
            Ok(())
        }
        Err(error) => Err(error),
    }
}

/// Each bounded filename has a record containing the original path and observed text.
fn load_snapshot(snapshot: &Path) -> Result<(PathBuf, String)> {
    Ok(serde_json::from_slice(&std::fs::read(snapshot)?)?)
}

/// Remembers the exact content the agent read or wrote, without rereading disk.
pub fn save_snapshot(directory: &Path, agent: &str, file: &Path, content: &[u8]) -> Result<()> {
    prepare_snapshot(directory, agent, file)?;
    let snapshot = snapshot_path(directory, agent, file)?;
    let parent = snapshot.parent().context("Snapshot has no parent")?;
    let mut output = tempfile::NamedTempFile::new_in(parent)?;
    serde_json::to_writer(&mut output, &(file, std::str::from_utf8(content)?))?;
    output.persist(snapshot)?;
    Ok(())
}

/// Prints `file` and remembers it as `agent`'s snapshot.
pub fn read(directory: &Path, agent: &str, file: &Path) -> Result<()> {
    prepare_snapshot(directory, agent, file)?;
    let content = String::from_utf8(teamtypev::sandbox::read_file(
        directory,
        &directory.join(file),
    )?)
    .with_context(|| format!("Could not read {}", file.display()))?;
    let mut stdout = std::io::stdout().lock();
    stdout.write_all(content.as_bytes())?;
    stdout.flush()?;
    save_snapshot(directory, agent, file, content.as_bytes())
}

/// Prints unified diffs from `agent`'s snapshots to the current content, of `file` or of every
/// file the agent has a snapshot of.
pub fn diff(directory: &Path, agent: &str, file: Option<&Path>) -> Result<()> {
    let root = snapshot_root(directory, agent)?;
    if let Some(file) = file {
        snapshot_path(directory, agent, file)?;
    }
    let files: Vec<PathBuf> = file.map_or_else(
        || {
            std::fs::read_dir(&root)
                .into_iter()
                .flatten()
                .filter_map(|entry| {
                    load_snapshot(&entry.ok()?.path())
                        .ok()
                        .map(|(file, _)| file)
                })
                .collect()
        },
        |file| vec![file.to_path_buf()],
    );
    for file in files {
        let Ok((saved_file, old)) = load_snapshot(&snapshot_path(directory, agent, &file)?) else {
            println!(
                "No snapshot of {} for {agent}; use agent-read first.",
                file.display()
            );
            continue;
        };
        anyhow::ensure!(saved_file == file, "Snapshot path collision");
        let new = teamtypev::sandbox::read_file(directory, &directory.join(&file))
            .ok()
            .and_then(|bytes| String::from_utf8(bytes).ok())
            .unwrap_or_default();
        if old != new {
            let name = file.display().to_string();
            print!(
                "{}",
                similar::TextDiff::from_lines(&old, &new)
                    .unified_diff()
                    .header(
                        &format!("{name} (last read or written)"),
                        &format!("{name} (now)")
                    )
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn agent_edit_deadline_preserves_submitted_request() -> Result<()> {
        let (updates, delivery) = watch::channel(Delivery::Unsent);
        let err = await_confirmation(&delivery, std::future::pending(), Duration::ZERO)
            .await
            .expect_err("an unresponsive daemon must time out before submission");
        assert!(err.to_string().contains("No edit was sent"));

        let (reply, confirmation) = tokio::sync::oneshot::channel();
        let submitted = async {
            updates.send_replace(Delivery::Pending);
            confirmation.await?;
            updates.send_replace(Delivery::Accepted);
            Ok(())
        };
        let wait = await_confirmation(&delivery, submitted, Duration::ZERO);
        tokio::pin!(wait);
        assert!(
            tokio::time::timeout(Duration::from_millis(20), &mut wait)
                .await
                .is_err()
        );
        assert!(reply.send(()).is_ok());
        wait.await?;

        for (phase, expected) in [
            (Delivery::Pending, "outcome unknown"),
            (Delivery::Accepted, "accepted the edit"),
            (Delivery::Rejected, "rejected"),
        ] {
            updates.send_replace(phase);
            let error = await_confirmation(&delivery, async { bail!("rejected") }, TIMEOUT)
                .await
                .expect_err("the exchange returned an error");
            assert!(error.to_string().contains(expected));
        }
        Ok(())
    }

    fn op(expected: &str, replacement: &str) -> (usize, usize, usize, usize, String) {
        let op = single_op(expected, replacement).unwrap().unwrap();
        let (start, end) = (op.range.start, op.range.end);
        (
            start.line,
            start.character,
            end.line,
            end.character,
            op.replacement,
        )
    }

    #[test]
    fn single_op_replaces_only_the_differing_middle() {
        assert!(single_op("same", "same").unwrap().is_none());
        // One of two items is removed: the whole line, not `A⏎\item `.
        let removed_item = single_op("\\item A\n\\item B\n", "\\item B\n")
            .unwrap()
            .unwrap();
        assert_eq!(
            serde_json::to_value(removed_item).unwrap(),
            serde_json::json!({
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 1, "character": 0}},
                "replacement": "",
            })
        );
        assert_eq!(op("a\nb\n", "a\nb\nc\n"), (2, 0, 2, 0, "c\n".into()));
        assert_eq!(op("a\nxyz\n", "a\nxQz\n"), (1, 1, 1, 2, "Q".into()));
        assert_eq!(op("a\nb\nc\n", "a\nc\n"), (1, 0, 2, 0, String::new()));
        assert_eq!(op("aa", "a"), (0, 1, 0, 2, String::new()));
    }

    #[test]
    fn snapshots_need_a_teamtypev_directory_and_never_create_one() {
        let dir = tempfile::tempdir().unwrap();
        assert!(snapshot_path(dir.path(), "ann", Path::new("f.txt")).is_err());
        assert!(!dir.path().join(".teamtypev").exists());
    }

    #[test]
    fn snapshots_follow_reads() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join(".teamtypev")).unwrap();
        let file = Path::new("sub/f.txt");
        std::fs::create_dir_all(dir.path().join("sub")).unwrap();
        std::fs::write(dir.path().join(file), "one\n").unwrap();
        read(dir.path(), "ann", file).unwrap();
        std::fs::write(dir.path().join(file), "two\n").unwrap();
        let snapshot =
            load_snapshot(&snapshot_path(dir.path(), "ann", file).expect("snapshot path"))
                .expect("snapshot")
                .1;
        assert_eq!(snapshot, "one\n");
        diff(dir.path(), "ann", None).expect("diff");
        save_snapshot(dir.path(), "ann", file, b"two\n").expect("save snapshot");
        let snapshot =
            load_snapshot(&snapshot_path(dir.path(), "ann", file).expect("snapshot path"))
                .expect("snapshot")
                .1;
        assert_eq!(snapshot, "two\n");
    }

    #[test]
    fn replace_once_needs_exactly_one_occurrence() {
        assert_eq!(replace_once("a b c", "b", "B").unwrap(), "a B c");
        assert!(replace_once("a b c", "x", "B").is_err());
        assert!(replace_once("a b b", "b", "B").is_err());
        assert!(replace_once("a b c", "", "B").is_err());
        assert!(replace_once("aaa", "aa", "X").is_err());
        assert!(replace_once("ééé", "éé", "X").is_err());
    }

    #[test]
    fn snapshot_names_cannot_escape_or_collide_after_file_directory_changes() {
        let dir = tempfile::tempdir().expect("project");
        std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
        assert!(snapshot_path(dir.path(), "..", Path::new("config")).is_err());
        assert!(snapshot_path(dir.path(), "ann", Path::new("/tmp/source")).is_err());
        assert!(snapshot_path(dir.path(), "ann", Path::new("../config")).is_err());
        save_snapshot(dir.path(), "ann", Path::new("a"), b"old parent").expect("parent snapshot");
        save_snapshot(dir.path(), "ann", Path::new("a/b"), b"new child").expect("child snapshot");
        save_snapshot(dir.path(), "ann", Path::new("a"), b"parent again").expect("parent update");
        let parent = snapshot_path(dir.path(), "ann", Path::new("a")).expect("parent path");
        let child = snapshot_path(dir.path(), "ann", Path::new("a/b")).expect("child path");
        assert_eq!(
            load_snapshot(&parent).expect("parent record").1,
            "parent again"
        );
        assert_eq!(load_snapshot(&child).expect("child record").1, "new child");
    }

    #[test]
    fn single_op_preserves_unicode_prefix_and_multiline_suffix() {
        assert_eq!(
            op("é🙂中\nkeep\n", "é🙂文\nkeep\n"),
            (0, 2, 0, 3, "文".into())
        );
        assert_eq!(
            op("é\n🙂\nend", "é\n中\n文\nend"),
            (1, 0, 1, 1, "中\n文".into())
        );
        assert_eq!(op("", "🙂\n"), (0, 0, 0, 0, "🙂\n".into()));
        assert_eq!(op("🙂\n", ""), (0, 0, 1, 0, String::new()));
    }
}
