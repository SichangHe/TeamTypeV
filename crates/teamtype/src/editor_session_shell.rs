// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! `teamtypev client --session`: the input and output around `editor_session.rs`. It reads the
//! plugin on stdin, keeps a connection to the daemon and 1 journal per tab, and performs the
//! core's actions in their order.

use std::collections::HashMap;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{Read as _, Write as _};
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
use std::path::{Path, PathBuf};
use std::process::exit;
use std::sync::mpsc::RecvTimeoutError;
use std::time::{Duration, SystemTime};

use anyhow::{Context as _, Result};
use futures::{SinkExt as _, StreamExt as _};
use serde::Deserialize;
use serde_json::{Value, json};
use tokio::net::UnixStream;
use tokio::net::unix::{OwnedReadHalf, OwnedWriteHalf};
use tokio::signal::unix::{SignalKind, signal};
use tokio::sync::{mpsc, oneshot};
use tokio::time::{Instant, sleep, sleep_until};
use tokio_util::codec::{FramedRead, FramedWrite, LinesCodec};
use tracing::{debug, warn};

use crate::config::{AppConfig, CONFIG_DIR};
use crate::daemon::{DocMessage, DocumentActorHandle};
use crate::editor::handle_editor_connection;
use crate::editor_protocol::{
    EditorProtocolMessageFromEditor as ToDaemon, EditorProtocolMessageToEditor as ToEditor,
    IncomingMessage, JSONRPCId, JSONRPCResponse, OutgoingMessage,
};
use crate::editor_session::{Action, Client, Event, FromPlugin, Journal, Record, Resume, Splice};
use crate::jsonrpc_forwarder::{ContentLengthCodec, JSONRPCForwarder as _, UnixJSONRPCForwarder};
use crate::path::{AbsolutePath, FileUri};
use crate::store::{self, Busy, SAVING_FILE, STORE_FILE};
use crate::{editor, sandbox, trash};

const RECONNECT_EVERY: Duration = Duration::from_millis(200);
const RETRY_AFTER: Duration = Duration::from_secs(1);
/// For the daemon's answers once the editor is gone.
const LAST_ANSWERS: Duration = Duration::from_secs(2);
/// The same for an editor that brings texts back: its journals are kept, and its next client, which
/// may be started at once, cannot take one that this client still holds.
const LAST_ANSWERS_IF_KEPT: Duration = Duration::from_millis(300);
/// The daemon forgets a session after 30 days without an edit of it.
const STALE_AFTER: Duration = Duration::from_hours(29 * 24);
/// A rewrite takes far less.
const STALE_NEW_AFTER: Duration = Duration::from_secs(60);

/// The journals that this client holds, locked while it does.
///
/// The rules of a journal file, `.teamtypev/tabs/<tab>`. 2 holders of 1 journal would each send it.
/// - hold: the one that has the lock on the file that is at the path. A lock got after `open` counts
///   only if that file is still there ([`locked_at`]), as its holder may have replaced or removed it
/// - only the holder writes: it appends, or replaces the file
/// - replace: write and lock the new file, rename it over the path, only then unlock the old one
/// - remove: unlink, only then unlock
/// - hand on: to unlock and close the file, unchanged, for whoever takes it next
/// - move: a holder that hands its text to another tab renames the file, and keeps the lock
/// - a text that is to be sent is in 1 journal, also after a kill at any point
/// - remove only once the daemon answered the text, a copy of it is written, or the user gave it up
struct Journals {
    directory: PathBuf,
    open: HashMap<String, File>,
    /// Hears of a journal that cannot be read.
    to_plugin: Option<mpsc::UnboundedSender<String>>,
}

/// Unlocks a journal that stays for another to take. Closing it is not enough: a child that this
/// process is just starting holds the open file, and so the lock, until it runs its program.
fn let_go(file: &File) {
    if let Err(error) = file.unlock() {
        warn!("Could not unlock a journal: {error}");
    }
}

impl Drop for Journals {
    fn drop(&mut self) {
        self.open.values().for_each(let_go);
    }
}

/// A tab's name becomes a file name.
fn is_tab_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 64
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}

fn locked(file: File) -> Option<File> {
    match file.try_lock() {
        Ok(()) => Some(file),
        Err(TryLockError::WouldBlock) => None,
        Err(TryLockError::Error(error)) => {
            warn!("Could not lock a journal: {error}");
            None
        }
    }
}

/// Locks `file`, opened at `path`, if it is still the file there: a holder replaces or removes it
/// before it unlocks, and a lock on the one from before holds nothing.
pub fn locked_at(file: File, path: &Path) -> Option<File> {
    let file = locked(file)?;
    let (ours, there) = (file.metadata().ok()?, fs::metadata(path).ok()?);
    ((ours.dev(), ours.ino()) == (there.dev(), there.ino())).then_some(file)
}

/// The file that a journal is of, as far as its first record can be read.
fn uri_in_journal(text: &[u8]) -> Option<String> {
    let mut lines = text.split(|b| *b == b'\n');
    lines.find_map(|line| {
        let record: Value = serde_json::from_slice(line).ok()?;
        Some(record["All"]["uri"].as_str()?.to_string())
    })
}

fn write_record(file: &mut File, record: &Record) -> Result<()> {
    let mut line = serde_json::to_vec(record)?;
    line.push(b'\n');
    // 1 call, so that a kill tears at most the end.
    file.write_all(&line)?;
    Ok(())
}

/// The first line of a journal. Another number: records of another form.
const FORMAT_LINE: &[u8] = b"{\"format\":1}\n";

/// What the journal's whole lines say, and their length in bytes. A last line without its end is
/// what a kill leaves, and nothing that left the client depends on it. `None`: this program cannot
/// read one of the others, so what follows it would be lost unsaid.
fn read_journal(text: &[u8]) -> Option<(Journal, usize)> {
    let n_bytes = text.iter().rposition(|b| *b == b'\n')? + 1;
    let records = text[..n_bytes].strip_prefix(FORMAT_LINE)?;
    let lines = records.split_inclusive(|b| *b == b'\n');
    let records: Result<Vec<Record>, _> = lines.map(serde_json::from_slice).collect();
    Some((Journal::read(records.ok()?).ok()?, n_bytes))
}

impl Journals {
    fn new(base_dir: &Path) -> Self {
        Self {
            directory: base_dir.join(CONFIG_DIR).join("tabs"),
            open: HashMap::new(),
            to_plugin: None,
        }
    }

    /// Takes the tab's journal, unless another client holds it.
    fn take(&mut self, tab: &str) -> Option<(Journal, SystemTime)> {
        if !is_tab_name(tab) || self.open.contains_key(tab) {
            return None;
        }
        let path = self.directory.join(tab);
        let file = OpenOptions::new()
            .read(true)
            .append(true)
            .open(&path)
            .ok()?;
        let mut file = locked_at(file, &path)?;
        let changed = file.metadata().and_then(|m| m.modified()).ok()?;
        let mut text = vec![];
        file.read_to_end(&mut text).ok()?;
        // No record was ever written whole: there is no text to keep or to warn of.
        if FORMAT_LINE.starts_with(&text) {
            let _ = fs::remove_file(&path);
            return None;
        }
        let Some((journal, n_bytes)) = read_journal(&text) else {
            self.set_aside(tab, &text);
            return None;
        };
        // What is appended must not go on a torn line.
        if n_bytes < text.len() {
            file.set_len(n_bytes.try_into().ok()?).ok()?;
        }
        self.open.insert(tab.to_string(), file);
        Some((journal, changed))
    }

    /// Moves a journal that cannot be read, whose lock the caller has, to the trash, and says so.
    /// Where no copy can be written, it stays, and the editor is told where.
    fn set_aside(&self, tab: &str, text: &[u8]) {
        let Some(base_dir) = self.directory.parent().and_then(Path::parent) else {
            return;
        };
        let file = uri_in_journal(text)
            .and_then(|uri| FileUri::try_from(uri).ok())
            .and_then(|uri| {
                let file = uri.to_absolute_path();
                crate::path::RelativePath::try_from_absolute(base_dir, &file).ok()
            });
        let name = file.unwrap_or_else(|| crate::path::RelativePath::new(tab));
        let n = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH);
        let n = n.map_or(0, |n| u64::try_from(n.as_millis()).unwrap_or(0));
        let journal = self.directory.join(tab);
        let kept = match trash::keep_whole(base_dir, &name, text, n) {
            Ok(kept) => {
                let _ = fs::remove_file(journal);
                kept
            }
            Err(error) => {
                warn!("Could not copy a journal that cannot be read: {error:#}");
                journal
            }
        };
        warn!(
            "A journal that cannot be read is in {}: it may hold text that was never shared",
            kept.display()
        );
        if let Some(to_plugin) = &self.to_plugin {
            let params = json!({"file": kept, "unreadable": true});
            let copied = json!({"jsonrpc": "2.0", "method": "copied", "params": params});
            let _ = to_plugin.send(copied.to_string());
        }
    }

    fn has(&self, tab: &str) -> bool {
        is_tab_name(tab) && self.directory.join(tab).exists()
    }

    fn release(&mut self, tab: &str) {
        if let Some(file) = self.open.remove(tab) {
            let_go(&file);
        }
    }

    /// Forgets what an ended editor left of a tab, if no client holds it and all of it was sent: `true` then.
    fn forget_sent(&mut self, tab: &str) -> bool {
        let Some((journal, _)) = self.take(tab) else {
            return false;
        };
        let is_sent = journal.is_all_sent();
        if is_sent {
            self.forget(tab);
        } else {
            self.release(tab);
        }
        is_sent
    }

    /// Removes the next files of journals that clients which were killed in a rewrite left.
    fn remove_stale_new(&self) {
        let entries = fs::read_dir(&self.directory).into_iter().flatten();
        for path in entries.filter_map(|entry| Some(entry.ok()?.path())) {
            let is_new = path.extension().is_some_and(|it| it == "new");
            let age = fs::metadata(&path)
                .and_then(|m| m.modified())
                .map(|at| at.elapsed());
            // Only an old one: its writer locks it right after it made it.
            if is_new
                && age.is_ok_and(|age| age.is_ok_and(|age| age > STALE_NEW_AFTER))
                && File::open(&path).is_ok_and(|file| locked_at(file, &path).is_some())
            {
                let _ = fs::remove_file(path);
            }
        }
    }

    /// The tabs that have a journal.
    fn all(&self) -> Vec<String> {
        let entries = fs::read_dir(&self.directory).into_iter().flatten();
        let names = entries.filter_map(|entry| entry.ok()?.file_name().into_string().ok());
        names.filter(|name| is_tab_name(name)).collect()
    }

    fn append(&mut self, tab: &str, record: &Record) -> Result<()> {
        let file = self.open.get_mut(tab).context("The journal is not open")?;
        write_record(file, record)
    }

    fn rewrite(&mut self, tab: &str, record: &Record) -> Result<()> {
        anyhow::ensure!(is_tab_name(tab), "{tab:?} cannot name a tab");
        fs::create_dir_all(&self.directory)?;
        let path = self.directory.join(tab);
        anyhow::ensure!(
            self.open.contains_key(tab) || !path.try_exists()?,
            "Another client writes this journal"
        );
        let new = self.directory.join(format!("{tab}.new"));
        let _ = fs::remove_file(&new);
        let file = OpenOptions::new()
            .append(true)
            .create_new(true)
            .mode(0o600)
            .open(&new)?;
        let mut file = locked(file).context("Another client writes this journal")?;
        file.write_all(FORMAT_LINE)?;
        write_record(&mut file, record)?;
        fs::rename(new, path)?;
        // Only now: this drops the lock on the file before, which guards the path until here.
        self.open.insert(tab.to_string(), file);
        Ok(())
    }

    fn rename(&mut self, from: &str, tab: &str) -> Result<()> {
        anyhow::ensure!(is_tab_name(tab), "{tab:?} cannot name a tab");
        anyhow::ensure!(self.open.contains_key(from), "The journal is not open");
        fs::rename(self.directory.join(from), self.directory.join(tab))?;
        if let Some(file) = self.open.remove(from) {
            self.open.insert(tab.to_string(), file);
        }
        Ok(())
    }

    fn forget(&mut self, tab: &str) {
        if self.open.contains_key(tab) {
            let _ = fs::remove_file(self.directory.join(tab));
            // Only now unlocked: nothing else takes it in between.
            self.open.remove(tab);
        }
    }
}

fn is_running(pid: u32) -> bool {
    let Ok(pid) = i32::try_from(pid) else {
        return false;
    };
    let result = nix::sys::signal::kill(nix::unistd::Pid::from_raw(pid), None);
    !matches!(result, Err(nix::errno::Errno::ESRCH))
}

type Daemon = (
    FramedRead<OwnedReadHalf, LinesCodec>,
    FramedWrite<OwnedWriteHalf, LinesCodec>,
);

/// Takes the daemon's lock and runs one in this process, without peers, reachable only by the
/// caller: it merges and saves by the same rules as any. A daemon that starts meanwhile waits.
fn run_a_daemon(base_dir: &Path) -> Result<(Daemon, DocumentActorHandle)> {
    let store = base_dir.join(sandbox::STORE_DIR);
    anyhow::ensure!(store.join(STORE_FILE).is_file(), "there is no saved data");
    // Asked before the marker is written: with it, taking the lock would wait and block.
    if store::is_locked(&store)? || editor::is_running(base_dir)? {
        return Err(Busy("a daemon or another client has the store".into()).into());
    }
    let config = AppConfig {
        base_dir: base_dir.to_path_buf(),
        ..AppConfig::default()
    };
    let (marker, own) = (store.join(SAVING_FILE), std::process::id().to_string());
    fs::write(&marker, &own)?;
    let daemon = DocumentActorHandle::new(&config, false, true).inspect_err(|_| {
        // The lock went to another: whoever waits for it must not take that one for a save.
        if fs::read_to_string(&marker).is_ok_and(|writer| writer == own) {
            let _ = fs::remove_file(&marker);
        }
    })?;
    Ok((connect_to(&daemon)?, daemon))
}

/// A connection to the daemon in this process.
fn connect_to(daemon: &DocumentActorHandle) -> Result<Daemon> {
    let (ours, theirs) = UnixStream::pair()?;
    let id = daemon.next_connection_id();
    tokio::spawn(handle_editor_connection(theirs, daemon.clone(), id));
    let (lines, socket) = ours.into_split();
    let lines = FramedRead::new(lines, LinesCodec::new());
    let socket = FramedWrite::new(socket, LinesCodec::new());
    Ok((lines, socket))
}

async fn stop_the_daemon(base_dir: PathBuf, daemon: DocumentActorHandle) {
    let (stopped, has_stopped) = oneshot::channel();
    daemon.send_message(DocMessage::Stop(stopped)).await;
    let _ = has_stopped.await;
    let _ = fs::remove_file(base_dir.join(sandbox::STORE_DIR).join(SAVING_FILE));
}

/// What can be told of a message that is not UTF-8. `serde_json` takes a string as bytes whatever
/// they are, and does not look into those that are skipped.
#[derive(Deserialize)]
struct Unreadable {
    id: Option<Value>,
    method: String,
    params: UnreadableParams,
}

#[derive(Deserialize)]
struct UnreadableParams {
    #[serde(default)]
    tab: String,
    #[serde(default)]
    uri: String,
    resume: Option<Resume>,
    text: Option<Bytes>,
    region: Option<UnreadableRegion>,
}

#[derive(Deserialize)]
struct UnreadableRegion {
    from: usize,
    text: Bytes,
}

#[derive(Default)]
struct Bytes(Vec<u8>);

impl<'de> Deserialize<'de> for Bytes {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl serde::de::Visitor<'_> for Visitor {
            type Value = Bytes;

            fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
                formatter.write_str("a string")
            }

            fn visit_bytes<E: serde::de::Error>(self, bytes: &[u8]) -> Result<Bytes, E> {
                Ok(Bytes(bytes.to_vec()))
            }
        }
        deserializer.deserialize_bytes(Visitor)
    }
}

/// What an editor without a session says on the standard input of `teamtypev save`. It may be
/// said again after any failure or kill, with the same text or a newer one: docs/editor-session.md.
#[derive(Deserialize)]
struct Saving {
    /// The text that the editor and the daemon last had in common.
    base: String,
    /// The editor's text now. The file gets it, merged with what others did since `base`.
    text: String,
    /// A new name for the edit that this run makes.
    session: String,
    /// The edits sent since `base` that may or may not have arrived, in the order they were sent:
    /// those of the editor's own session, and 1 for each `save` that did not succeed.
    #[serde(default)]
    sent: Vec<Sent>,
}

#[derive(Deserialize)]
struct Sent {
    session: String,
    /// The edit's number in its session; 1 for a `save`.
    n: u64,
    /// The editor's text after the edit.
    text: String,
}

/// Saves what an editor without a session has, through the daemon, or one run for this alone.
/// Input that is cut off changes nothing.
///
/// # Errors
///
/// When the input is incomplete, or neither a daemon nor the saved data can take the text.
pub async fn save(base_dir: &Path, file: &Path) -> Result<()> {
    let _limit = end_unless_saved();
    let mut stdin = FramedRead::new(tokio::io::stdin(), ContentLengthCodec);
    let input = stdin.next().await.context("the input is cut off")??;
    let input = input.map_err(|_| anyhow::anyhow!("the input is not UTF-8"))?;
    let saving: Saving = serde_json::from_str(&input).context("cannot read the input")?;
    let uri = AbsolutePath::try_from(std::path::absolute(file)?)?
        .to_file_uri()
        .to_string();
    let give_up = Instant::now() + BUSY_LIMIT;
    // 2 connections, as the `open` of one forgets the sessions that the same one asked about, and
    // a `save` that fails later must still learn of them.
    let (asking, editing, offline) = loop {
        let forwarder = UnixJSONRPCForwarder {};
        if let Ok(asking) = forwarder.connect_stream(base_dir).await
            && let Ok(editing) = forwarder.connect_stream(base_dir).await
        {
            break (asking, editing, None);
        }
        match run_a_daemon(base_dir) {
            Ok((asking, offline)) => break (asking, connect_to(&offline)?, Some(offline)),
            Err(error) if error.is::<Busy>() && Instant::now() < give_up => {
                sleep(RECONNECT_EVERY).await;
            }
            Err(error) if error.is::<Busy>() => {
                return Err(error.context("the TeamTypeV daemon does not answer"));
            }
            Err(error) => return Err(error),
        }
    };
    save_through(asking, editing, uri, saving).await?;
    if let Some(daemon) = offline {
        stop_the_daemon(base_dir.to_path_buf(), daemon).await;
    }
    Ok(())
}

/// Sends no `close`: that would forget this run's session, and the editor may not learn that the
/// run succeeded. The end of the connection closes the file.
async fn save_through(
    mut asking: Daemon,
    mut editing: Daemon,
    uri: String,
    saving: Saving,
) -> Result<()> {
    let mut n_requests = 0;
    let mut ask = async |(lines, socket): &mut Daemon, payload: ToDaemon| -> Result<Value> {
        n_requests += 1;
        let id = n_requests;
        let mut value = serde_json::to_value(IncomingMessage::Request {
            id: id.into(),
            payload,
        })?;
        value["jsonrpc"] = "2.0".into();
        socket.send(value.to_string()).await?;
        loop {
            let line = lines.next().await.context("the daemon ended")??;
            let mut answer: Value = serde_json::from_str(&line)?;
            if answer["id"] == json!(id) {
                anyhow::ensure!(answer["error"].is_null(), "{}", answer["error"]["message"]);
                return Ok(answer["result"].take());
            }
        }
    };
    let mut base = saving.base;
    let mut applied = HashMap::new();
    for sent in saving.sent {
        // Asked about each session, which then takes no more edits: what is still on its way
        // cannot arrive behind this run.
        if !applied.contains_key(&sent.session) {
            let question = ToDaemon::Applied {
                uri: uri.clone(),
                session: sent.session.clone(),
                version: false,
            };
            let n = ask(&mut asking, question).await?["n"].as_u64();
            applied.insert(sent.session.clone(), n);
        }
        // Edits that the daemon got are part of the document: sent again, they would double.
        if applied[&sent.session].is_some_and(|n| sent.n <= n) {
            base = sent.text;
        }
    }
    ask(
        &mut editing,
        ToDaemon::Open {
            uri: uri.clone(),
            content: base.clone(),
            saves_file: false,
            daemon_writes: true,
            session: Some(saving.session.clone()),
            version: None,
        },
    )
    .await?;
    if saving.text != base {
        let delta = Splice::between(&base, &saving.text, None).to_editor_delta(&base);
        let delta = delta.map_err(|_| anyhow::anyhow!("the texts cannot be compared"))?;
        let edit = ToDaemon::Edit {
            uri: uri.clone(),
            revision: 0,
            delta,
            session: Some(saving.session),
            n: Some(1),
        };
        ask(&mut editing, edit).await?;
    }
    ask(&mut editing, ToDaemon::Save { uri }).await?;
    Ok(())
}

/// How long `save` waits for a daemon that starts or ends, or another that saves.
const BUSY_LIMIT: Duration = Duration::from_secs(10);

/// Within this, whoever takes the lock to save lets go of it; a daemon that waits gets it then.
const SAVE_LIMIT: Duration = Duration::from_secs(25);

/// Ends the program unless what this returns is dropped in time. A thread of its own: whatever
/// blocks, the lock is let go.
fn end_unless_saved() -> std::sync::mpsc::Sender<()> {
    let (saved, wait) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        if wait.recv_timeout(SAVE_LIMIT) == Err(RecvTimeoutError::Timeout) {
            let limit_s = SAVE_LIMIT.as_secs();
            warn!("Error: not saved within {limit_s} s; what stands above says why");
            exit(1);
        }
    });
    saved
}

enum FromDaemon {
    Connected(mpsc::UnboundedSender<String>),
    /// The first attempt to connect found no daemon.
    Absent,
    Line(String),
    Disconnected,
}

/// Passes messages on until the connection ends; `false`: nobody listens any more.
async fn serve(
    mut lines: FramedRead<OwnedReadHalf, LinesCodec>,
    mut socket: FramedWrite<OwnedWriteHalf, LinesCodec>,
    events: mpsc::UnboundedSender<FromDaemon>,
) -> bool {
    let (to_daemon, mut queued) = mpsc::unbounded_channel::<String>();
    tokio::spawn(async move {
        while let Some(line) = queued.recv().await {
            if socket.send(line).await.is_err() {
                break;
            }
        }
    });
    if events.send(FromDaemon::Connected(to_daemon)).is_err() {
        return false;
    }
    while let Some(Ok(line)) = lines.next().await {
        if events.send(FromDaemon::Line(line)).is_err() {
            return false;
        }
    }
    events.send(FromDaemon::Disconnected).is_ok()
}

/// Keeps a connection to the daemon, again and again, and tells what comes of it.
async fn keep_connected(base_dir: PathBuf, events: mpsc::UnboundedSender<FromDaemon>) {
    let mut is_first = true;
    loop {
        match (UnixJSONRPCForwarder {}).connect_stream(&base_dir).await {
            Ok((lines, socket)) => {
                if !serve(lines, socket, events.clone()).await {
                    return;
                }
            }
            Err(error) => {
                debug!("No daemon yet: {error:#}");
                if is_first && events.send(FromDaemon::Absent).is_err() {
                    return;
                }
            }
        }
        is_first = false;
        sleep(RECONNECT_EVERY).await;
    }
}

fn daemon_event(line: &str) -> Option<Event> {
    let message = serde_json::from_str::<OutgoingMessage>(line)
        .inspect_err(|error| warn!("The daemon sent what this client does not know: {error}"))
        .ok()?;
    let answer = |id: JSONRPCId, result| match id {
        JSONRPCId::Usize(id) => Some(Event::Answer {
            id: id as u64,
            result,
        }),
        _ => None,
    };
    match message {
        OutgoingMessage::Response(JSONRPCResponse::RequestSuccess { id, result }) => {
            answer(id, Ok(result))
        }
        OutgoingMessage::Response(JSONRPCResponse::RequestError { id, error }) => {
            answer(id?, Err(error.message))
        }
        OutgoingMessage::Notification(ToEditor::Edit {
            uri,
            revision,
            delta,
        }) => Some(Event::Patch {
            uri,
            revision: revision as u64,
            delta,
        }),
        OutgoingMessage::Notification(cursor @ ToEditor::Cursor { .. }) => {
            let mut value = serde_json::to_value(cursor).ok()?;
            Some(Event::Cursor(value["params"].take()))
        }
    }
}

/// One core with what it acts on.
struct Shell {
    client: Client,
    journals: Journals,
    base_dir: PathBuf,
    to_daemon: Option<mpsc::UnboundedSender<String>>,
    /// Absent for a client that sends what an editor left.
    to_plugin: Option<mpsc::UnboundedSender<String>>,
    /// Sends what an editor left: the plugin hears from it only of texts kept as copies.
    is_left: bool,
    /// The plugin said what it resumes, so what editors left may be sent.
    has_hello: bool,
    /// Tabs of ended editors that this plugin brings back: theirs to send.
    resuming: Vec<String>,
    /// How long the daemon's answers are waited for once the editor is gone.
    last_answers: Duration,
    /// Where the daemon's messages come in, and the daemon that runs here while it saves.
    events: mpsc::UnboundedSender<FromDaemon>,
    /// With what ends this program if that daemon does not end in time.
    offline: Option<(
        DocumentActorHandle,
        tokio::task::JoinHandle<bool>,
        std::sync::mpsc::Sender<()>,
    )>,
    retry_at: Option<Instant>,
    is_done: bool,
}

impl Shell {
    fn step(&mut self, event: Event) -> Result<()> {
        for action in self.client.step(event) {
            self.perform(action)?;
        }
        Ok(())
    }

    fn perform(&mut self, action: Action) -> Result<()> {
        match action {
            // Without its journal the client cannot keep its promise: it ends, and the plugin
            // says so.
            Action::Journal { tab, record } => {
                if let Err(error) = self.journals.append(&tab, &record) {
                    self.step(Event::NoJournal {
                        tab,
                        why: format!("{error:#}"),
                    })?;
                }
            }
            Action::Rewrite { tab, record } => {
                if let Err(error) = self.journals.rewrite(&tab, &record) {
                    self.step(Event::NoJournal {
                        tab,
                        why: format!("{error:#}"),
                    })?;
                }
            }
            Action::Offline => {
                if let Err(error) = self.run_a_daemon() {
                    if error.is::<Busy>() {
                        debug!("Saving waits: {error:#}");
                        self.step(Event::Busy)?;
                    } else {
                        let why = format!("no daemon can run here: {error:#}");
                        self.step(Event::NoOffline(why))?;
                    }
                }
            }
            Action::OfflineDone => self.stop_the_daemon(),
            Action::Forget { tab } => self.journals.forget(&tab),
            Action::Rename { from, tab } => self.journals.rename(&from, &tab)?,
            Action::Daemon { id, message } => {
                let message = match id {
                    Some(id) => IncomingMessage::Request {
                        id: usize::try_from(id)?.into(),
                        payload: message,
                    },
                    None => IncomingMessage::Notification { payload: message },
                };
                let mut value = serde_json::to_value(message)?;
                value["jsonrpc"] = "2.0".into();
                if let Some(to_daemon) = &self.to_daemon {
                    // A connection that ended is told of by its reader.
                    let _ = to_daemon.send(value.to_string());
                }
            }
            Action::Plugin(message) => {
                if let Some(to_plugin) = self.to_plugin.as_ref().filter(|_| !self.is_left) {
                    let _ = to_plugin.send(message.to_string());
                }
            }
            Action::Patch(message) => {
                if let Some(to_plugin) = self.to_plugin.as_ref().filter(|_| !self.is_left) {
                    let _ = to_plugin.send(message);
                }
            }
            Action::RetryLater => self.retry_at = Some(Instant::now() + RETRY_AFTER),
            Action::Trash { uri, text, tab } => {
                if !self.trash(&uri, &text) {
                    // Let go of, it is no longer this client's to remove.
                    self.journals.release(&tab);
                    let why = "a copy of its text could not be written".into();
                    self.step(Event::NoJournal { tab, why })?;
                }
            }
            Action::Exit => self.is_done = true,
        }
        Ok(())
    }

    /// `false`: there is no copy.
    fn trash(&self, uri: &str, text: &str) -> bool {
        let path = FileUri::try_from(uri.to_string()).and_then(|uri| {
            let file = uri.to_absolute_path();
            crate::path::RelativePath::try_from_absolute(&self.base_dir, &file).or_else(|error| {
                // The folder was moved since the journal was written: the copy goes by the name.
                let name = file.file_name().and_then(|name| name.to_str());
                name.map(crate::path::RelativePath::new).ok_or(error)
            })
        });
        let kept = path.and_then(|path| {
            // A journal that cannot be removed has every later client keep its text again.
            if let Some(kept) = trash::find(&self.base_dir, &path, text) {
                return Ok(kept);
            }
            let n = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
            trash::keep_whole(&self.base_dir, &path, text, n.as_millis().try_into()?)
        });
        match kept {
            Ok(file) => {
                warn!("Text that could not be shared is in {}", file.display());
                if let Some(to_plugin) = &self.to_plugin {
                    let params = json!({"uri": uri, "file": file});
                    let copied = json!({"jsonrpc": "2.0", "method": "copied", "params": params});
                    let _ = to_plugin.send(copied.to_string());
                }
            }
            Err(error) => {
                warn!("Text of {uri} could not be shared or kept: {error:#}");
                return false;
            }
        }
        true
    }

    fn run_a_daemon(&mut self) -> Result<()> {
        let ((lines, socket), daemon) = run_a_daemon(&self.base_dir)?;
        let connection = tokio::spawn(serve(lines, socket, self.events.clone()));
        self.offline = Some((daemon, connection, end_unless_saved()));
        Ok(())
    }

    fn stop_the_daemon(&mut self) {
        if let Some((daemon, connection, limit)) = self.offline.take() {
            // Nothing that it still says counts, least of all that it ended.
            connection.abort();
            self.to_daemon = None;
            let base_dir = self.base_dir.clone();
            tokio::spawn(async move {
                stop_the_daemon(base_dir, daemon).await;
                drop(limit);
            });
        }
    }

    fn daemon(&mut self, event: FromDaemon) -> Result<()> {
        match event {
            FromDaemon::Absent => Ok(()),
            FromDaemon::Connected(to_daemon) => {
                self.to_daemon = Some(to_daemon);
                let gone = self.client.disconnected_files().filter(|uri| {
                    let path = FileUri::try_from((*uri).to_string());
                    path.is_ok_and(|uri| !Path::new(&*uri.to_absolute_path()).exists())
                });
                let gone: Vec<String> = gone.map(str::to_string).collect();
                for uri in gone {
                    self.step(Event::Gone { uri })?;
                }
                self.step(Event::Connected)
            }
            FromDaemon::Line(line) => daemon_event(&line).map_or(Ok(()), |event| self.step(event)),
            FromDaemon::Disconnected => {
                self.to_daemon = None;
                self.step(Event::Disconnected)
            }
        }
    }

    /// A message of the plugin. `true`: there is now more of what ended editors left to send.
    /// A message that is not UTF-8, which the plugin made of a text that is not: the client goes
    /// on, and says which tab and line.
    fn unreadable(&mut self, message: &[u8]) -> Result<()> {
        let message: Unreadable = match serde_json::from_slice(message) {
            Ok(message) => message,
            Err(error) => {
                warn!("The plugin sent what cannot be read: {error}");
                return Ok(());
            }
        };
        let params = message.params;
        let (from, text) = match (params.text, params.region) {
            (Some(text), _) => (0, text),
            (None, Some(region)) => (region.from, region.text),
            (None, None) => (0, Bytes::default()),
        };
        let line = match std::str::from_utf8(&text.0) {
            Ok(_) => 0,
            Err(error) => {
                let before = &text.0[..error.valid_up_to()];
                before.split(|byte| *byte == b'\n').count() - 1
            }
        };
        let (tab, uri) = (params.tab.clone(), params.uri);
        let event = match params.resume {
            _ if message.method == "change" => Some(FromPlugin::Unreadable { tab, from, line }),
            Some(resume) if message.method == "open" => Some(FromPlugin::UnreadableResume {
                tab,
                uri,
                resume,
                line,
            }),
            _ => None,
        };
        if let Some(event) = event {
            let journal = match &event {
                FromPlugin::UnreadableResume { tab, .. } => self.journals.take(tab),
                _ => None,
            };
            return self.step(Event::Plugin {
                id: None,
                message: event,
                journal: journal.map(|(journal, _)| Box::new(journal)),
            });
        }
        let why = format!("line {} holds bytes that are not UTF-8", line + 1);
        let answer = match message.id {
            Some(id) => {
                let error = json!({"code": -32700, "message": why});
                json!({"jsonrpc": "2.0", "id": id, "error": error})
            }
            None if message.method == "open" => {
                let params = json!({"tab": params.tab, "why": why});
                json!({"jsonrpc": "2.0", "method": "stopped", "params": params})
            }
            None => {
                warn!("Could not read `{}`: {why}", message.method);
                return Ok(());
            }
        };
        if let Some(to_plugin) = &self.to_plugin {
            let _ = to_plugin.send(answer.to_string());
        }
        Ok(())
    }

    fn plugin(&mut self, message: &str) -> Result<bool> {
        let had_hello = self.has_hello;
        let mut has_unsent = false;
        let mut value: Value = serde_json::from_str(message)?;
        let id = value.get_mut("id").map(Value::take);
        let mut message: FromPlugin = match serde_json::from_value(value) {
            Ok(message) => message,
            Err(error) => {
                warn!("The plugin sent what this client does not know: {error}");
                if let (Some(id), Some(to_plugin)) = (id, &self.to_plugin) {
                    let error = json!({"code": -32601, "message": error.to_string()});
                    let answer = json!({"jsonrpc": "2.0", "id": id, "error": error});
                    let _ = to_plugin.send(answer.to_string());
                }
                return Ok(false);
            }
        };
        if let FromPlugin::Hello { resuming, .. } = &message {
            self.has_hello = true;
            self.resuming = resuming.clone().unwrap_or_default();
            if resuming.is_some() {
                self.last_answers = LAST_ANSWERS_IF_KEPT;
            }
        }
        // A tab of this client is held, so this finds nothing of it.
        if let FromPlugin::Close {
            tab, drop: true, ..
        } = &message
            && !self.journals.forget_sent(tab)
        {
            self.resuming.retain(|name| name != tab);
            has_unsent = true;
        }
        // A client that ended may have got as far as a journal of `tab`, which the plugin did not
        // hear of: it is held, to be written over. Where `old` is gone, it was renamed for it.
        let own = match &mut message {
            FromPlugin::Open {
                tab,
                restored: Some(old),
                ..
            } => {
                let own = self.journals.take(tab);
                own.filter(|_| !self.journals.has(old)).map(|(journal, _)| {
                    old.clone_from(tab);
                    Box::new(journal)
                })
            }
            _ => None,
        };
        let journal = own.or_else(|| match &message {
            FromPlugin::Open {
                restored: Some(tab),
                ..
            }
            | FromPlugin::Open {
                tab,
                resume: Some(_),
                ..
            }
            | FromPlugin::UnreadableResume { tab, .. } => self
                .journals
                .take(tab)
                .map(|(journal, _)| Box::new(journal)),
            _ => None,
        });
        self.step(Event::Plugin {
            id,
            message,
            journal,
        })?;
        Ok(!had_hello && self.has_hello || has_unsent)
    }
}

/// Sends what editors that are gone left, each journal on a connection of its own.
fn send_what_was_left(
    base_dir: &Path,
    name: &str,
    copies: Option<&mpsc::UnboundedSender<String>>,
    resuming: &[String],
) -> Vec<tokio::task::JoinHandle<()>> {
    let mut tasks = vec![];
    let journals = Journals::new(base_dir);
    journals.remove_stale_new();
    for tab in journals.all() {
        if resuming.contains(&tab) {
            continue;
        }
        let mut journals = Journals::new(base_dir);
        journals.to_plugin = copies.cloned();
        let Some((journal, changed)) = journals.take(&tab) else {
            continue;
        };
        if is_running(journal.pid()) {
            journals.release(&tab);
            continue;
        }
        let is_stale = changed.elapsed().is_ok_and(|age| age > STALE_AFTER);
        // Kept only for a text that an editor may bring back, and no editor does so for this long.
        if journal.restores() && journal.is_all_sent() {
            if is_stale {
                journals.forget(&tab);
            }
            continue;
        }
        let name = format!("{name}-left-{tab}");
        let base_dir = base_dir.to_path_buf();
        let copies = copies.cloned();
        tasks.push(tokio::spawn(async move {
            if let Err(error) =
                send_left(base_dir, name, tab, journals, journal, is_stale, copies).await
            {
                warn!("Could not send what an editor left: {error:#}");
            }
        }));
    }
    tasks
}

async fn send_left(
    base_dir: PathBuf,
    name: String,
    tab: String,
    journals: Journals,
    journal: Journal,
    is_stale: bool,
    copies: Option<mpsc::UnboundedSender<String>>,
) -> Result<()> {
    let (client, actions) = Client::for_left(name, tab, journal, is_stale);
    let (events, mut from_daemon) = mpsc::unbounded_channel();
    let mut shell = Shell {
        client,
        journals,
        base_dir: base_dir.clone(),
        to_daemon: None,
        to_plugin: copies,
        is_left: true,
        has_hello: true,
        resuming: vec![],
        last_answers: LAST_ANSWERS,
        events: events.clone(),
        offline: None,
        retry_at: None,
        is_done: false,
    };
    for action in actions {
        shell.perform(action)?;
    }
    let connection = tokio::spawn(keep_connected(base_dir, events));
    while !shell.is_done {
        tokio::select! {
            Some(event) = from_daemon.recv() => shell.daemon(event)?,
            () = sleep_until(shell.retry_at.unwrap_or_else(Instant::now)), if shell.retry_at.is_some() => {
                shell.retry_at = None;
                shell.step(Event::Retry)?;
            }
        }
    }
    connection.abort();
    Ok(())
}

/// Serves the plugin on stdin and stdout until its end.
///
/// # Errors
///
/// When a journal cannot be written, or the plugin's messages cannot be read.
pub async fn run(base_dir: &Path) -> Result<()> {
    // An editor that quits hangs up on its programs; this one still has to read what it was sent.
    let mut hang_ups = signal(SignalKind::hangup())?;
    let name = format!("{:016x}", rand::random::<u64>());
    let (to_plugin, mut queued) = mpsc::unbounded_channel::<String>();
    let stdout = tokio::spawn(async move {
        let mut stdout = FramedWrite::new(tokio::io::stdout(), ContentLengthCodec);
        while let Some(message) = queued.recv().await {
            if stdout.send(message).await.is_err() {
                break;
            }
        }
    });
    let mut stdin = FramedRead::new(tokio::io::stdin(), ContentLengthCodec);
    let (events, mut from_daemon) = mpsc::unbounded_channel();
    let connection = tokio::spawn(keep_connected(base_dir.to_path_buf(), events.clone()));
    let mut journals = Journals::new(base_dir);
    journals.to_plugin = Some(to_plugin.clone());
    let mut shell = Shell {
        client: Client::new(name.clone()),
        journals,
        base_dir: base_dir.to_path_buf(),
        to_daemon: None,
        to_plugin: Some(to_plugin),
        is_left: false,
        has_hello: false,
        resuming: vec![],
        last_answers: LAST_ANSWERS,
        events,
        offline: None,
        retry_at: None,
        is_done: false,
    };
    let mut left = vec![];
    let mut deadline = None;
    // Not before it is known whether a daemon is there: a save would else run one beside it.
    let mut has_tried = false;
    while !shell.is_done {
        tokio::select! {
            message = stdin.next(), if has_tried && deadline.is_none() => {
                if let Some(Err(error)) = &message {
                    warn!("Cannot read the plugin, so this client ends: {error:#}");
                }
                if let Some(Ok(message)) = message {
                    let message = match message {
                        Ok(message) => message,
                        Err(bytes) => {
                            shell.unreadable(&bytes)?;
                            continue;
                        }
                    };
                    if shell.plugin(&message)? && shell.to_daemon.is_some() {
                        left.extend(send_what_was_left(base_dir, &name, shell.to_plugin.as_ref(), &shell.resuming));
                    }
                } else {
                    deadline = Some(Instant::now() + shell.last_answers);
                    shell.step(Event::EditorGone)?;
                }
            }
            Some(event) = from_daemon.recv() => {
                has_tried = true;
                let is_new = matches!(event, FromDaemon::Connected(_));
                shell.daemon(event)?;
                if is_new && shell.has_hello {
                    left.extend(send_what_was_left(base_dir, &name, shell.to_plugin.as_ref(), &shell.resuming));
                }
            }
            () = sleep_until(shell.retry_at.unwrap_or_else(Instant::now)), if shell.retry_at.is_some() => {
                shell.retry_at = None;
                shell.step(Event::Retry)?;
            }
            () = sleep_until(deadline.unwrap_or_else(Instant::now)), if deadline.is_some() => break,
            _ = hang_ups.recv() => {}
        }
    }
    connection.abort();
    let deadline = deadline.unwrap_or_else(|| Instant::now() + LAST_ANSWERS);
    for task in left {
        let _ = tokio::time::timeout_at(deadline, task).await;
    }
    // All that is queued for the plugin goes out.
    drop(shell);
    let _ = tokio::time::timeout_at(deadline.max(Instant::now() + RETRY_AFTER), stdout).await;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::sync::atomic::{AtomicU32, Ordering};

    /// Nothing after a line that cannot be read is dropped unsaid: the whole journal is kept.
    #[test]
    fn a_journal_that_cannot_be_read_goes_to_the_trash_and_a_torn_line_is_cut_off() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let (to_plugin, mut told) = mpsc::unbounded_channel();
        let mut journals = Journals::new(&base_dir);
        journals.to_plugin = Some(to_plugin);
        fs::create_dir_all(&journals.directory).expect("made");
        let all = serde_json::to_string(&Record::All(Box::default())).expect("a record");
        let format = std::str::from_utf8(FORMAT_LINE).expect("text");
        // Of a build before the format was named, of a newer one, and damaged.
        let unreadable = [
            format!("{all}\n\"Opened\"\n"),
            format!("{{\"format\":2}}\n{all}\n"),
            format!("{format}{all}\n{{\"Forwarded\":[]}}\n\"Opened\"\n"),
            format!("{format}{all}\n\0\0\0\n\"Opened\"\n"),
        ];
        for text in &unreadable {
            fs::write(journals.directory.join("tab"), text).expect("written");
            assert!(journals.take("tab").is_none(), "{text}");
            assert!(!journals.has("tab"), "{text}");
            let message: Value =
                serde_json::from_str(&told.try_recv().expect("told")).expect("JSON");
            let kept = message["params"]["file"].as_str().expect("a file");
            assert_eq!(fs::read_to_string(kept).expect("a copy"), *text);
        }
        let whole = format!("{format}{all}\n\"Opened\"\n");
        fs::write(journals.directory.join("tab"), format!("{whole}\"Clos")).expect("written");
        assert!(journals.take("tab").is_some());
        journals.append("tab", &Record::Closing).expect("appended");
        journals.release("tab");
        let text = fs::read_to_string(journals.directory.join("tab")).expect("there");
        assert_eq!(text, format!("{whole}\"Closing\"\n"));
        assert!(told.try_recv().is_err(), "nothing else is said");

        for nothing in ["", "{\"form", format] {
            fs::write(journals.directory.join("tab"), nothing).expect("written");
            assert!(journals.take("tab").is_none(), "{nothing}");
            assert!(!journals.has("tab"), "{nothing}");
            assert!(told.try_recv().is_err(), "{nothing}");
        }

        // No copy can be written.
        fs::remove_dir_all(base_dir.join(CONFIG_DIR).join("trash")).expect("removed");
        fs::write(base_dir.join(CONFIG_DIR).join("trash"), "").expect("in the way");
        fs::write(journals.directory.join("tab"), &unreadable[0]).expect("written");
        assert!(journals.take("tab").is_none());
        let message: Value = serde_json::from_str(&told.try_recv().expect("told")).expect("JSON");
        let kept = message["params"]["file"].as_str().expect("a file");
        assert_eq!(fs::read_to_string(kept).expect("it stays"), unreadable[0]);
    }

    /// A journal goes to the trash as its only copy: more of them than the trash holds all stay.
    #[test]
    fn no_copy_of_a_journal_makes_room_for_the_next() {
        for (n, n_bytes) in [(25, 100), (2, 10_000_000)] {
            let directory = tempfile::tempdir().expect("a directory");
            let base_dir = directory.path().canonicalize().expect("canonical");
            let mut journals = Journals::new(&base_dir);
            fs::create_dir_all(&journals.directory).expect("made");
            for i in 0..n {
                let text = format!("{i}{}\n", "-".repeat(n_bytes));
                fs::write(journals.directory.join(format!("tab{i}")), text).expect("written");
                assert!(journals.take(&format!("tab{i}")).is_none());
            }
            let trash = base_dir.join(CONFIG_DIR).join("trash");
            assert_eq!(fs::read_dir(trash).expect("the trash").count(), n);
        }
    }

    /// 2 clients that each took it would each send what an editor left, and it would stand twice.
    #[test]
    fn a_journal_that_clients_keep_rewriting_has_1_holder_at_a_time() {
        let directory = tempfile::tempdir().expect("a directory");
        let record = Record::All(Box::default());
        Journals::new(directory.path())
            .rewrite("tab", &record)
            .expect("a journal");
        let n_holders = AtomicU32::new(0);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    let mut journals = Journals::new(directory.path());
                    for _ in 0..20_000 {
                        if journals.take("tab").is_none() {
                            continue;
                        }
                        assert_eq!(n_holders.fetch_add(1, Ordering::SeqCst), 0, "2 hold it");
                        journals.rewrite("tab", &record).expect("rewritten");
                        n_holders.fetch_sub(1, Ordering::SeqCst);
                        journals.release("tab");
                    }
                });
            }
        });
    }

    #[test]
    fn a_journal_that_its_holder_forgets_is_not_taken_again() {
        let directory = tempfile::tempdir().expect("a directory");
        let record = Record::All(Box::default());
        for _ in 0..2_000 {
            let mut journals = Journals::new(directory.path());
            journals.rewrite("tab", &record).expect("a journal");
            journals.release("tab");
            let n_takes = AtomicU32::new(0);
            std::thread::scope(|scope| {
                for _ in 0..2 {
                    scope.spawn(|| {
                        let mut journals = Journals::new(directory.path());
                        while !journals.all().is_empty() {
                            if journals.take("tab").is_some() {
                                n_takes.fetch_add(1, Ordering::SeqCst);
                                journals.forget("tab");
                            }
                        }
                    });
                }
            });
            assert_eq!(n_takes.into_inner(), 1);
        }
    }

    #[test]
    fn a_journal_that_another_may_hold_is_not_written_over() {
        let directory = tempfile::tempdir().expect("a directory");
        let record = Record::All(Box::default());
        let mut holder = Journals::new(directory.path());
        holder.rewrite("tab", &record).expect("a journal");
        let mut other = Journals::new(directory.path());
        assert!(other.rewrite("tab", &record).is_err());
    }

    /// A client whose plugin has said nothing, on a directory with the journal `old` that an
    /// ended editor left, with text that has no answer.
    fn shell_with_a_left_journal(base_dir: &Path) -> (Shell, mpsc::UnboundedReceiver<String>) {
        let uri = format!("file://{}/file.txt", base_dir.display());
        let saved = json!({"All": {"uri": uri, "pid": 1, "base": "one\n", "log": [],
            "pending": [], "turn": 0, "seen": 0, "session": null, "folded": 0, "since": 0,
            "version": null, "opened": true, "closing": false, "restores": true}});
        let typed = json!({"Typed": {"splice": {"from": 0, "n_deleted": 0, "insert": "typed\n"},
            "turn": 1}});
        let mut journals = Journals::new(base_dir);
        let [saved, typed] = [saved, typed].map(|it| serde_json::from_value(it).expect("a record"));
        journals.rewrite("old", &saved).expect("a journal");
        journals.append("old", &typed).expect("its text");
        let (to_plugin, told) = mpsc::unbounded_channel();
        let shell = Shell {
            client: Client::new("c".into()),
            journals: Journals::new(base_dir),
            base_dir: base_dir.to_path_buf(),
            to_daemon: None,
            to_plugin: Some(to_plugin),
            is_left: false,
            has_hello: false,
            resuming: vec![],
            last_answers: LAST_ANSWERS,
            events: mpsc::unbounded_channel().0,
            offline: None,
            retry_at: None,
            is_done: false,
        };
        (shell, told)
    }

    #[test]
    fn a_left_journal_stays_while_neither_it_nor_a_copy_can_be_written() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let (mut shell, _told) = shell_with_a_left_journal(&base_dir);
        // Neither the journal's next file nor a copy can be made.
        fs::create_dir(base_dir.join(CONFIG_DIR).join("tabs/old.new")).expect("in the way");
        fs::write(base_dir.join(CONFIG_DIR).join("trash"), "").expect("in the way");
        let (journal, _) = shell.journals.take("old").expect("the journal");
        let (client, actions) = Client::for_left("left".into(), "old".into(), journal, false);
        shell.client = client;
        for action in actions {
            shell.perform(action).expect("performed");
        }
        let left = Journals::new(&base_dir).take("old");
        assert!(left.is_some_and(|(journal, _)| !journal.is_all_sent()));
    }

    /// As the client that renamed `old` for `new` left it, when it was killed right after.
    #[test]
    fn a_handover_that_a_killed_client_began_goes_on() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let (mut shell, mut told) = shell_with_a_left_journal(&base_dir);
        let tabs = base_dir.join(CONFIG_DIR).join("tabs");
        fs::rename(tabs.join("old"), tabs.join("new")).expect("renamed");
        open_restored(&mut shell, &base_dir);
        let told: Vec<String> = std::iter::from_fn(|| told.try_recv().ok()).collect();
        let is_bad = |it: &String| it.contains("\"copied\"") || it.contains("\"stopped\"");
        assert!(!told.iter().any(is_bad), "{told:?}");
        assert!(told.iter().any(|it| it.contains("\"opened\"")), "{told:?}");
    }

    /// A client that was killed as it set the old journal aside had made one for the new tab.
    #[test]
    fn a_handover_that_left_2_journals_sends_the_old_one() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let (mut shell, mut told) = shell_with_a_left_journal(&base_dir);
        let tabs = base_dir.join(CONFIG_DIR).join("tabs");
        // Its text is not the buffer's, so that the old one is not renamed.
        fs::copy(tabs.join("old"), tabs.join("new")).expect("copied");
        let more = json!({"Typed": {"splice": {"from": 0, "n_deleted": 0, "insert": "more "},
            "turn": 2}});
        let mut journals = Journals::new(&base_dir);
        journals.take("old").expect("the journal");
        let more = serde_json::from_value(more).expect("a record");
        journals.append("old", &more).expect("its text");
        drop(journals);
        open_restored(&mut shell, &base_dir);
        let told: Vec<String> = std::iter::from_fn(|| told.try_recv().ok()).collect();
        assert!(
            !told.iter().any(|it| it.contains("\"stopped\"")),
            "{told:?}"
        );
        assert!(shell.client.disconnected_files().count() > 0);
        assert!(shell.journals.open.contains_key("old"), "to be sent");
    }

    #[test]
    fn a_text_of_a_moved_folder_is_copied_and_only_once() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let (shell, _told) = shell_with_a_left_journal(&base_dir);
        for _ in 0..2 {
            assert!(shell.trash("file:///moved/from/file.txt", "typed"));
            std::thread::sleep(Duration::from_millis(2));
        }
        let trash = base_dir.join(CONFIG_DIR).join("trash");
        assert_eq!(fs::read_dir(trash).expect("the trash").count(), 1);
    }

    #[tokio::test]
    async fn what_a_killed_rewrite_left_goes_once_it_is_old() {
        let directory = tempfile::tempdir().expect("a directory");
        let tabs = directory.path().join(CONFIG_DIR).join("tabs");
        fs::create_dir_all(&tabs).expect("made");
        let old = File::create(tabs.join("old.new")).expect("made");
        old.set_modified(SystemTime::now() - 2 * STALE_NEW_AFTER)
            .expect("aged");
        File::create(tabs.join("fresh.new")).expect("made");
        send_what_was_left(directory.path(), "c", None, &[]);
        assert!(!tabs.join("old.new").exists());
        assert!(tabs.join("fresh.new").exists(), "its writer may be at it");
    }

    /// What VS Code sends for a buffer that it brought back.
    fn open_restored(shell: &mut Shell, base_dir: &Path) {
        let uri = format!("file://{}/file.txt", base_dir.display());
        let hello = json!({"method": "hello", "params": {"pid": 1, "resuming": ["new", "old"]}});
        let open = json!({"method": "open", "params": {"tab": "new", "uri": uri,
            "text": "typed\none\n", "restored": "old"}});
        for message in [hello, open] {
            shell.plugin(&message.to_string()).expect("read");
        }
    }

    /// A child that this process starts holds its open files, and so their locks, until it runs
    /// its program. A duplicate of the file holds them in the same way.
    #[test]
    fn a_journal_that_was_let_go_is_free_though_a_child_still_has_it_open() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        drop(shell_with_a_left_journal(&base_dir));
        for is_released in [true, false] {
            let mut holder = Journals::new(&base_dir);
            holder.take("old").expect("the journal");
            let _childs = holder.open["old"].try_clone().expect("a duplicate");
            if is_released {
                holder.release("old");
            } else {
                drop(holder);
            }
            assert!(
                Journals::new(&base_dir).take("old").is_some(),
                "{is_released}"
            );
        }
    }

    /// The holder may be one that never sends it: the editor's text must not just go.
    #[test]
    fn a_restored_text_whose_journal_another_holds_is_kept_as_a_copy() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let (mut shell, mut told) = shell_with_a_left_journal(&base_dir);
        let mut holder = Journals::new(&base_dir);
        let _held = holder.take("old").expect("the journal");
        open_restored(&mut shell, &base_dir);
        let told: Vec<String> = std::iter::from_fn(|| told.try_recv().ok()).collect();
        assert!(told.iter().any(|it| it.contains("\"copied\"")), "{told:?}");
    }
}
