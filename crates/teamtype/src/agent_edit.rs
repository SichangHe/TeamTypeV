// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! One guarded edit sent to the running daemon as a short-lived editor.
//!
//! Going through the daemon instead of the file on disk matters because the daemon ignores disk
//! changes to a file that an editor has open.
//!
//! An edit is made once or not at all, also if the daemon or this program ends in the middle. The
//! edit is named (see `named_edits`), so that after a lost connection the daemon, or without one
//! its store, tells whether it has it, and then takes no more of that name. A run that was
//! interrupted before it could tell its caller leaves a [`Record`], which answers the same command
//! run again. Design: `docs/robustness.md`.

use std::fs::File;
use std::io::{Read, Write};
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use futures::{SinkExt, StreamExt};
use serde_json::Value;
use teamtypev::editor_protocol::{EditorProtocolMessageFromEditor, IncomingMessage};
use teamtypev::editor_session_shell::locked_at;
use teamtypev::jsonrpc_forwarder::{JSONRPCForwarder, UnixJSONRPCForwarder};
use teamtypev::path::AbsolutePath;
use teamtypev::store::Store;
use teamtypev::types::{EditorTextDelta, EditorTextOp, TextDelta};
use tokio::net::unix::{OwnedReadHalf, OwnedWriteHalf};
use tokio::sync::watch;
use tokio_util::codec::{FramedRead, FramedWrite, LinesCodec};

use crate::agent_core::{self, Act, Exchange, Find, Msg};

const PROBE_ID: usize = 0;
const OPEN_ID: usize = 1;
const BARRIER_ID: usize = 2;
const EDIT_ID: usize = 3;
const APPLIED_ID: usize = 5;
const SAVE_ID: usize = 6;
const TIMEOUT: Duration = Duration::from_secs(30);
/// How long the daemon or its store is tried after the daemon went away in the middle of an edit.
const GONE_WAIT: Duration = Duration::from_secs(10);
/// A record older than this answers nothing and is removed.
const RECORD_LIFE: Duration = Duration::from_hours(1);
const NO_EDIT_SENT: &str = "Daemon did not answer in time. No edit was sent.";
const NEEDS_DAEMON: &str =
    "Agent edit needs a running daemon (`teamtypev share` or `teamtypev join`)";
const TOO_OLD: &str = "Agent edit rejected: the TeamTypeV daemon is too old for it. Nothing was changed. Update TeamTypeV and start the daemon again";

const FORGOTTEN: &str = "the daemon no longer remembers it. Nothing was applied now. Look at the file, and run the command again if the edit is missing";

const HUNG_RERUN: &str = "It is not known whether the edit of an earlier, interrupted run of this command is in: the daemon does not answer. Nothing was sent now. Run the same command again once the daemon answers";
const UNCHECKED: &str = "An earlier, interrupted run of this command made this edit, the file does not show it, and the daemon cannot be asked for its text, so it is not known whether the edit is still there. Nothing was applied now. Run the same command again once the daemon answers";
const UNDONE: &str = "An earlier, interrupted run of this command made this edit, and it was changed or undone since. Nothing was applied now. The same command run again applies it";

/// Prints to standard error. Once an edit may be sent, a caller that closed it must not turn a
/// success into a failure, as the panic of `eprintln!` would.
pub fn tell(message: &str) {
    let _ = writeln!(std::io::stderr(), "{message}");
}

type Daemon = (
    FramedRead<OwnedReadHalf, LinesCodec>,
    FramedWrite<OwnedWriteHalf, LinesCodec>,
);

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
    match tokio::time::timeout(timeout, &mut exchange).await {
        Ok(result) => result,
        Err(_) if matches!(*delivery.borrow(), Delivery::Unsent) => bail!(NO_EDIT_SENT),
        Err(_) => {
            tell(
                "Still waiting for confirmation. Interrupting will not cancel the edit. To learn the outcome then, run the same command again: it will not be applied twice.",
            );
            exchange.await
        }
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
/// Replaces the only occurrence of `old` in `file` with `new`, returning the content for the
/// agent's snapshot. An error means that the edit was not made and will not be, unless it says that
/// this is not known.
///
/// The record that is returned is to be removed once the caller was told of the success.
///
/// The edit is computed from the file's current content on disk, which the daemon writes, so a
/// stale snapshot held by the caller cannot revert other people's changes. The daemon then opens
/// the file with that content and answers with an edit only if its own content differs; a cursor
/// request without ranges follows as a barrier: its response arrives after any such edit. Edits
/// by others that arrive after the barrier are merged by the daemon like concurrent edits between
/// editors.
pub async fn run(
    directory: &Path,
    agent: &str,
    file: &Path,
    old: &str,
    new: &str,
) -> Result<(String, Option<Record>)> {
    let command = serde_json::to_vec(&(agent, file, old, new))?;
    let key = blake3::hash(&command).to_hex();
    run_replacing(directory, Some(&key), file, Some(old), new).await
}

/// Makes `file` hold exactly `text`, as one edit that keeps what others changed outside the part
/// that differs. For restoring an earlier version. Fails like `run` without a running daemon.
/// Running it again changes nothing that it made already, so it leaves no record.
pub async fn restore(directory: &Path, file: &Path, text: &str) -> Result<()> {
    run_replacing(directory, None, file, None, text).await?;
    Ok(())
}

/// `old` is the only text replaced, or the whole text when `None`. `key` names the command whose
/// records are kept.
async fn run_replacing(
    directory: &Path,
    key: Option<&str>,
    file: &Path,
    old: Option<&str>,
    new: &str,
) -> Result<(String, Option<Record>)> {
    let path = directory.join(file);
    // The daemon would create a missing file with `expected` as its content.
    if !path.is_file() {
        bail!("Agent edit rejected: {} is not a file", path.display());
    }
    let uri = AbsolutePath::try_from(path.clone())?
        .to_file_uri()
        .to_string();
    let read = || {
        String::from_utf8(teamtypev::sandbox::read_file(directory, &path)?)
            .with_context(|| format!("Could not read {}", path.display()))
    };
    for (record, session, is_done) in key.map_or_else(Vec::new, |key| interrupted(directory, key)) {
        let is_in = if is_done {
            Some(true)
        } else {
            tokio::time::timeout(TIMEOUT, is_applied(directory, &uri, &session))
                .await
                .context(HUNG_RERUN)??
        };
        match is_in {
            Some(true) => {
                // Only a command with `old` leaves a record.
                let old = old.unwrap_or_default();
                let is_there =
                    |text: &str| text.contains(new) && (new.contains(old) || !text.contains(old));
                // The disk may lag behind the shared text, so the daemon writes it first.
                let written = tokio::time::timeout(TIMEOUT, write_out(directory, &uri, read()?))
                    .await
                    .context(UNCHECKED)
                    .and_then(|written| written.context(UNCHECKED));
                let text = read()?;
                if is_there(&text) {
                    tell(
                        "An earlier, interrupted run of this command had already made this edit. Nothing was applied now.",
                    );
                    return Ok((text, Some(record)));
                }
                written?;
                record.remove();
                bail!(UNDONE);
            }
            Some(false) => record.remove(),
            None => {
                record.remove();
                bail!(
                    "It is not known whether an earlier, interrupted run of this command made the edit: {FORGOTTEN}"
                );
            }
        }
    }
    let expected = read()?;
    let replacement = replace_in(&expected, old, new)?;
    if single_op(&expected, &replacement)?.is_none() {
        return Ok((replacement, None));
    }
    let session = format!("agent-edit-{:032x}", rand::random::<u128>());
    let mut record = None;
    let (updates, delivery) = watch::channel(Delivery::Unsent);
    let edit = Edit {
        directory,
        uri: &uri,
        session: &session,
        key,
        disk: expected,
        old,
        new,
    };
    let result =
        await_confirmation(&delivery, exchange(edit, &mut record, &updates), TIMEOUT).await;
    let phase = *delivery.borrow();
    match (result, phase) {
        // Once the daemon confirmed the edit, it has saved it.
        (Ok(()), _) | (Err(_), Delivery::Accepted) => Ok((replacement, record)),
        (Err(error), Delivery::Pending) => {
            let is_in = is_applied(directory, &uri, &session)
                .await
                .with_context(|| {
                    format!(
                        "{error:#}. It is not known whether the edit is in. Run the same command again once a daemon runs: it will not be applied twice"
                    )
                })?;
            if is_in == Some(true) {
                return Ok((replacement, record));
            }
            if let Some(record) = record {
                record.remove();
            }
            Err(error.context(match is_in {
                Some(_) => {
                    "Agent edit failed: the daemon did not take it. Nothing was changed".to_owned()
                }
                None => format!("It is not known whether the edit is in: {FORGOTTEN}"),
            }))
        }
        (Err(error), Delivery::Unsent | Delivery::Rejected) => {
            if let Some(record) = record {
                record.remove();
            }
            Err(error)
        }
    }
}

async fn send(
    daemon: &mut Daemon,
    id: usize,
    payload: EditorProtocolMessageFromEditor,
) -> Result<()> {
    let request = IncomingMessage::Request {
        id: id.into(),
        payload,
    };
    Ok(daemon.1.send(serde_json::to_string(&request)?).await?)
}

/// The answer to request `id`. A daemon tells a new editor where the others' cursors are before it.
async fn answer_to(daemon: &mut Daemon, id: usize) -> Result<Value> {
    loop {
        let line = daemon.0.next().await;
        let line = line.context("Daemon closed the connection before answering")??;
        let message: Value = serde_json::from_str(&line)?;
        if message["id"] == id {
            return Ok(message);
        }
    }
}

/// A daemon that cannot name edits is sent nothing but this question.
async fn ensure_names_edits(daemon: &mut Daemon) -> Result<()> {
    let question = EditorProtocolMessageFromEditor::DaemonWriter { named_edits: true };
    send(daemon, PROBE_ID, question).await?;
    let answer = answer_to(daemon, PROBE_ID).await?;
    anyhow::ensure!(answer["result"]["namedEdits"] == 1, TOO_OLD);
    Ok(())
}

/// Has the daemon write the shared text of the file, whose text on disk is `disk` now.
async fn write_out(directory: &Path, uri: &str, disk: String) -> Result<()> {
    let mut daemon = UnixJSONRPCForwarder {}.connect_stream(directory).await?;
    ensure_names_edits(&mut daemon).await?;
    let open = EditorProtocolMessageFromEditor::Open {
        uri: uri.to_owned(),
        content: disk,
        saves_file: false,
        daemon_writes: true,
        session: None,
        version: None,
    };
    send(&mut daemon, OPEN_ID, open).await?;
    let save = EditorProtocolMessageFromEditor::Save {
        uri: uri.to_owned(),
    };
    send(&mut daemon, SAVE_ID, save).await?;
    let answer = answer_to(&mut daemon, SAVE_ID).await?;
    anyhow::ensure!(
        answer.get("result").is_some(),
        "Daemon did not save: {answer}"
    );
    Ok(())
}

/// Whether the edit of `session` is in the shared text. The answer is final: a daemon that was asked
/// takes nothing more of the session, and one that ended cannot. Without a daemon its store tells.
///
/// `None`: the session is forgotten. It was saved before the edit was sent, so the daemon had it, and
/// dropped it for newer ones (`MAX_SESSIONS` in `named_edits`), for its age, or with its store.
async fn is_applied(directory: &Path, uri: &str, session: &str) -> Result<Option<bool>> {
    let ask = async |mut daemon: Daemon| {
        ensure_names_edits(&mut daemon).await?;
        let question = EditorProtocolMessageFromEditor::Applied {
            uri: uri.to_owned(),
            session: session.to_owned(),
            version: false,
        };
        send(&mut daemon, APPLIED_ID, question).await?;
        let answer = answer_to(&mut daemon, APPLIED_ID).await?;
        anyhow::ensure!(
            answer.get("result").is_some(),
            "Daemon did not tell: {answer}"
        );
        Ok(answer["result"]["n"].as_u64().map(|n| n == 1))
    };
    let deadline = Instant::now() + GONE_WAIT;
    loop {
        let answer = match (UnixJSONRPCForwarder {}).connect_stream(directory).await {
            Ok(daemon) => ask(daemon).await,
            Err(_) => Store::open(directory).map(|(_, saved)| {
                saved
                    .applied
                    .get(session)
                    .and_then(|it| Some(it.last()? == 1))
            }),
        };
        match answer {
            Err(error) if error.to_string() != TOO_OLD && Instant::now() < deadline => {
                tokio::time::sleep(Duration::from_millis(100)).await;
            }
            answer => return answer,
        }
    }
}

/// What a run leaves until it has told its caller the outcome, so that the same command run again
/// does not make the edit twice. It is a file named `<hash of the command>.<session>`, locked while
/// the run lives, to which `done` is appended once the daemon confirmed the edit.
pub struct Record {
    path: PathBuf,
    file: File,
}

fn records_dir(directory: &Path) -> PathBuf {
    directory.join(".teamtypev/agent-edits")
}

impl Record {
    fn create(directory: &Path, key: &str, session: &str) -> Result<Self> {
        let dir = records_dir(directory);
        teamtypev::sandbox::create_dir_all(directory, &dir)?;
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700))?;
        let temp = tempfile::NamedTempFile::new_in(&dir)?;
        temp.as_file().try_lock()?;
        temp.as_file().sync_all()?;
        let path = dir.join(format!("{key}.{session}"));
        let file = temp.persist(&path)?;
        Ok(Self { path, file })
    }

    pub fn remove(self) {
        if let Err(error) = std::fs::remove_file(&self.path) {
            tell(&format!(
                "Could not remove {}: {error}",
                self.path.display()
            ));
        }
    }
}

/// The files that a run of the command `key` may lock, each with whether it is old: its own records,
/// and whatever is old. Another command's run must never find its record locked by a look at it,
/// nor may a record be locked that is just being made.
fn to_lock(directory: &Path, key: &str) -> impl Iterator<Item = (PathBuf, bool)> {
    let entries = std::fs::read_dir(records_dir(directory))
        .into_iter()
        .flatten();
    entries.filter_map(move |entry| {
        let entry = entry.ok()?;
        let age = entry.metadata().ok()?.modified().ok()?.elapsed();
        let is_old = age.is_ok_and(|age| age > RECORD_LIFE);
        let name = entry.file_name();
        let is_own = name.to_str().is_some_and(|name| {
            name.strip_prefix(key)
                .is_some_and(|rest| rest.starts_with('.'))
        });
        (is_old || is_own).then(|| (entry.path(), is_old))
    })
}

/// The records that interrupted runs of the command `key` left, each with its session and whether
/// the daemon had confirmed it; locked, so that no other run takes them. Removes all that are old.
/// A run of the same command that holds one counts as running, also if it only looks.
fn interrupted(directory: &Path, key: &str) -> Vec<(Record, String, bool)> {
    let mut found = vec![];
    for (path, is_old) in to_lock(directory, key) {
        // The run that held it may have removed it between the 2.
        let file = File::open(&path).ok();
        let Some(file) = file.and_then(|file| locked_at(file, &path)) else {
            continue;
        };
        let mut record = Record { path, file };
        if is_old {
            record.remove();
            continue;
        }
        let Some(session) = record.path.extension().and_then(|it| it.to_str()) else {
            continue;
        };
        let session = session.to_owned();
        let mut text = String::new();
        let is_done = record.file.read_to_string(&mut text).is_ok() && text == "done\n";
        found.push((record, session, is_done));
    }
    found
}

/// One edit to send.
struct Edit<'a> {
    directory: &'a Path,
    uri: &'a str,
    session: &'a str,
    key: Option<&'a str>,
    disk: String,
    old: Option<&'a str>,
    new: &'a str,
}

async fn exchange(
    edit: Edit<'_>,
    record: &mut Option<Record>,
    delivery: &watch::Sender<Delivery>,
) -> Result<()> {
    let Edit {
        directory,
        uri,
        session,
        key,
        disk,
        old,
        new,
    } = edit;
    let mut daemon = UnixJSONRPCForwarder {}
        .connect_stream(directory)
        .await
        .context(NEEDS_DAEMON)?;
    ensure_names_edits(&mut daemon).await?;
    let requests = [
        (
            OPEN_ID,
            EditorProtocolMessageFromEditor::Open {
                uri: uri.to_owned(),
                content: disk.clone(),
                saves_file: false,
                daemon_writes: true,
                session: Some(session.to_owned()),
                version: None,
            },
        ),
        (
            BARRIER_ID,
            EditorProtocolMessageFromEditor::Cursor {
                uri: uri.to_owned(),
                ranges: vec![],
            },
        ),
    ];
    for (id, payload) in requests {
        send(&mut daemon, id, payload).await?;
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
    let close = || EditorProtocolMessageFromEditor::Close {
        uri: uri.to_owned(),
    };
    while let Some(line) = daemon.0.next().await {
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
        let msg = if message["method"] == "edit" && message["params"]["uri"] == uri {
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
                    send(&mut daemon, EDIT_ID + 1, close()).await?;
                    continue;
                };
                let edit = EditorProtocolMessageFromEditor::Edit {
                    uri: uri.to_owned(),
                    revision: state.seen,
                    delta: EditorTextDelta(vec![op]),
                    session: Some(session.to_owned()),
                    n: Some(1),
                };
                if let Some(key) = key {
                    *record = Some(Record::create(directory, key, session).context(
                        "Agent edit rejected: could not record it. Nothing was changed",
                    )?);
                }
                delivery.send_replace(Delivery::Pending);
                send(&mut daemon, EDIT_ID, edit).await?;
            }
            Act::SendClose => {
                delivery.send_replace(Delivery::Accepted);
                // Closing makes the daemon forget the session, so only a record that tells of
                // the success may let it.
                if let Some(record) = record.as_mut() {
                    writeln!(record.file, "done")?;
                }
                send(&mut daemon, EDIT_ID + 1, close()).await?;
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

    /// A run that takes a removed record would answer from an edit that another one dealt with.
    #[test]
    fn a_record_is_taken_by_1_run_and_not_after_it_is_removed() {
        use std::sync::atomic::{AtomicU32, Ordering};
        let directory = tempfile::tempdir().expect("a directory");
        let directory = directory.path().canonicalize().expect("canonical");
        for _ in 0..2_000 {
            drop(Record::create(&directory, "key", "session").expect("a record"));
            let n_takes = AtomicU32::new(0);
            std::thread::scope(|scope| {
                for _ in 0..2 {
                    scope.spawn(|| {
                        let path = records_dir(&directory).join("key.session");
                        while path.exists() {
                            for (record, ..) in interrupted(&directory, "key") {
                                n_takes.fetch_add(1, Ordering::SeqCst);
                                record.remove();
                            }
                        }
                    });
                }
            });
            assert_eq!(n_takes.into_inner(), 1);
        }
    }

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
    fn a_run_locks_no_fresh_record_of_another_command() {
        let dir = tempfile::tempdir().unwrap();
        let records = records_dir(dir.path());
        std::fs::create_dir_all(&records).unwrap();
        for name in ["a.1", "b.2", "bb.3", ".tmpX", "a.old"] {
            File::create(records.join(name)).unwrap();
        }
        let long_ago = std::time::SystemTime::now() - 2 * RECORD_LIFE;
        File::options()
            .write(true)
            .open(records.join("a.old"))
            .and_then(|file| file.set_modified(long_ago))
            .unwrap();
        let mut locked: Vec<_> = to_lock(dir.path(), "b").collect();
        locked.sort();
        assert_eq!(
            locked,
            [(records.join("a.old"), true), (records.join("b.2"), false)]
        );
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
