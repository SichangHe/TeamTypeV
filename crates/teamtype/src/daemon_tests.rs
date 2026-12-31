// SPDX-License-Identifier: AGPL-3.0-or-later

//! The daemon's document task, called as its loop calls it: a message at a time, or `None` when a
//! timer goes off. Tests move the clock on (`DocumentActor::ahead`) instead of waiting. What happens
//! to the files on the disk is tested in `files.rs` and `files_sim_tests.rs`.

use tempfile::{TempDir, tempdir};

use super::*;
use crate::document::Document;
use crate::editor_protocol::Version;
use crate::path::AbsolutePath;

mod races {
    use tempfile::{TempDir, tempdir};

    use super::*;
    include!("daemon_race_tests.rs");
}

fn try_actor(dir: &Path, is_host: bool, init: bool) -> Result<DocumentActor> {
    let (_tx, rx) = mpsc::channel(1);
    let (ping, _ping_rx) = broadcast::channel::<()>(1);
    let config = AppConfig {
        base_dir: dir.to_path_buf(),
        ..Default::default()
    };
    DocumentActor::new(rx, ping, config, init, is_host)
}

/// The sharer's daemon, after it read the files.
fn started(dir: &TempDir) -> DocumentActor {
    let mut actor = try_actor(dir.path(), true, false).expect("starts");
    actor.settle();
    actor
}

/// Two daemons with one id would make different changes with one name.
fn set_actor_id(dir: &TempDir, id: &str) {
    std::fs::create_dir(dir.path().join(".teamtypev")).unwrap();
    let here = std::fs::canonicalize(dir.path()).unwrap();
    let text = format!("{id}\n{}", here.display());
    std::fs::write(dir.path().join(".teamtypev/marker-id"), text).unwrap();
}

impl DocumentActor {
    fn handle(&mut self, message: DocMessage) {
        self.handle_message(Some(message));
    }

    /// The time passes; a timer goes off if it is due.
    fn pass(&mut self, time: Duration) {
        self.ahead += time;
        if self.wake_at().is_some_and(|at| at <= self.now()) {
            self.handle_message(None);
        }
    }

    /// Lets the time pass until nothing waits, or what is left keeps failing.
    fn settle(&mut self) {
        self.handle_message(None);
        for _ in 0..60 {
            let is_busy = self.files.is_waiting()
                || self.files.is_save_failing()
                || self.files.failures().next().is_some()
                || !self.waiting.is_empty()
                || !self.held.is_empty();
            let Some(at) = self.wake_at().filter(|_| is_busy) else {
                return;
            };
            self.pass(at.saturating_duration_since(self.now()));
        }
    }

    fn text(&self, path: &str) -> Option<&str> {
        self.shared_text(&RelativePath::new(path))
    }

    /// As a peer's change does.
    fn put(&mut self, path: &str, text: &str) {
        let text = document::Content::String(text.to_string());
        self.files.put(&RelativePath::new(path), Some(text));
    }

    fn assert_file_content(&self, file_path: &RelativePath, content: &str) {
        assert_eq!(self.shared_text(file_path), Some(content));
    }
}

fn absolute(actor: &DocumentActor, path: &RelativePath) -> AbsolutePath {
    AbsolutePath::from_parts(&actor.app_config.base_dir, path).expect("a path")
}

fn uri_of(actor: &DocumentActor, path: &str) -> String {
    absolute(actor, &RelativePath::new(path))
        .to_file_uri()
        .to_string()
}

fn setup_filesystem_for_testing() -> TempDir {
    let dir = tempdir().expect("a directory");
    std::fs::create_dir(dir.path().join("sub")).expect("made");
    for (path, text) in [
        ("file1", "content1"),
        ("file2", "content2"),
        ("sub/file3", "content3"),
    ] {
        std::fs::write(dir.path().join(path), text).expect("written");
    }
    dir
}

fn on_disk(dir: &TempDir, path: &str) -> Option<String> {
    std::fs::read_to_string(dir.path().join(path)).ok()
}

/// A question to the document's task, and its answer if it is there.
fn ask<T>(
    actor: &mut DocumentActor,
    message: impl FnOnce(oneshot::Sender<T>) -> DocMessage,
) -> oneshot::Receiver<T> {
    let (response_tx, response) = oneshot::channel();
    actor.handle(message(response_tx));
    response
}

fn start_git(actor: &mut DocumentActor, defer: bool) -> bool {
    let mut response = ask(actor, |response_tx| DocMessage::GitStarted {
        heads: vec![],
        defer,
        response_tx,
    });
    actor.settle();
    response.try_recv().expect("answered").expect("no failure")
}

fn finish_git(actor: &mut DocumentActor) -> Result<()> {
    let mut response = ask(actor, |response_tx| DocMessage::GitFinished { response_tx });
    actor.settle();
    response.try_recv().expect("answered")
}

/// The changes of `peer` come to the daemon, and the daemon's to it.
fn sync_with(actor: &mut DocumentActor, peer: &mut Document) {
    let (mut peer_state, mut state) = (SyncState::new(), SyncState::new());
    for _ in 0..8 {
        if let Some(message) = peer.generate_sync_message(&mut peer_state) {
            let old = std::mem::replace(&mut state, SyncState::new());
            let mut response = ask(actor, |response_tx| DocMessage::ReceiveSyncMessage {
                message,
                state: old,
                response_tx,
            });
            state = response.try_recv().expect("answered");
        }
        let old = std::mem::replace(&mut state, SyncState::new());
        let mut response = ask(actor, |response_tx| DocMessage::GenerateSyncMessage {
            peer_id: 77,
            state: old,
            response_tx,
        });
        let (new_state, message, _) = response.try_recv().expect("answered");
        state = new_state;
        if let Some(message) = message {
            let _ = peer.receive_sync_message_log_patches(message, &mut peer_state);
        }
    }
}

/// The answer to a save, after what it waits for.
fn save(actor: &mut DocumentActor, reader: &mut EditorReader, uri: &str) -> bool {
    let uri = uri.to_string();
    request(
        actor,
        reader.id,
        999,
        EditorProtocolMessageFromEditor::Save { uri },
    );
    actor.settle();
    let messages = received(actor, reader);
    let answers = messages.iter().filter_map(answered);
    let mut answers: Vec<_> = answers.filter(|(id, _)| *id == 999).collect();
    assert_eq!(answers.len(), 1, "{messages:?}");
    answers.remove(0).1
}

fn open_with(uri: &str, content: &str) -> EditorProtocolMessageFromEditor {
    EditorProtocolMessageFromEditor::Open {
        uri: uri.to_string(),
        content: content.to_string(),
        saves_file: false,
        daemon_writes: true,
        session: None,
        version: None,
    }
}

/// The shared directory is moved away and an empty one is at its path: as a mount point
/// is once its disk went away, or a fresh copy made in its place.
fn replace_with_an_empty_directory(dir: &Path, away: &Path) {
    std::fs::rename(dir, away.join("moved")).unwrap();
    std::fs::create_dir(dir).unwrap();
}

/// A rescan then took every file for deleted, and the others' files were deleted with
/// the next sync. Now the daemon stops and nothing is deleted, written, saved or sent, at whichever
/// disk access of a rescan it happens.
#[tokio::test]
async fn a_replaced_shared_directory_stops_the_daemon_and_deletes_nothing() {
    for point in 0..20 {
        let dir = setup_filesystem_for_testing();
        let away = tempdir().unwrap();
        let mut actor = started(&dir);
        let (base, moved_to) = (dir.path().to_path_buf(), away.path().to_path_buf());
        let replace = move || replace_with_an_empty_directory(&base, &moved_to);
        if point == 0 {
            replace();
        } else {
            let replace = sandbox::fault::Action::Outside(Box::new(replace));
            sandbox::fault::arm_at_any_point(dir.path(), point - 1, replace);
        }

        actor.handle(DocMessage::RescanFiles);
        actor.settle();
        let went = sandbox::fault::disarm() || point == 0;
        assert!(went || point > 3, "point {point} was not reached");
        if !went {
            break;
        }

        let mut response = ask(&mut actor, |response_tx| DocMessage::GenerateSyncMessage {
            peer_id: 0,
            state: SyncState::new(),
            response_tx,
        });
        assert!(
            response.try_recv().is_err(),
            "point {point}: a message was made"
        );
        assert_eq!(actor.text("file1"), Some("content1"));
        assert_eq!(actor.text("sub/file3"), Some("content3"));
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
        assert!(actor.base_lost);
        assert_eq!(actor.wake_at(), None);
    }
}

/// A peer may set the history id to empty bytes; reading it must not panic.
#[tokio::test]
async fn empty_history_id_from_a_peer_does_not_crash() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let empty = document::Content::Bytes(vec![]);
    actor.files.put(&RelativePath::new(HISTORY_ID), Some(empty));
    let mut response = ask(&mut actor, |response_tx| DocMessage::HistoryId {
        response_tx,
    });
    assert!(response.try_recv().is_ok());
}

#[tokio::test]
async fn hostile_peer_paths_do_not_crash_or_escape() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let mut peer = Document::load(&actor.files.doc_mut().save_copy());
    for key in [
        "../escape-by-dotdot",
        "/tmp/tt-escape-abs",
        "a/../../escape2",
        ".git/hooks/x",
    ] {
        let text = document::Content::String("x".into());
        peer.set_file(text, &RelativePath::new(key));
    }
    sync_with(&mut actor, &mut peer);
    actor.handle(DocMessage::RescanFiles);
    actor.settle();
    let above = dir.path().parent().unwrap();
    assert!(!above.join("escape-by-dotdot").exists() && !above.join("escape2").exists());
    assert!(!Path::new("/tmp/tt-escape-abs").exists() && !dir.path().join(".git").exists());
}

/// The files that a command makes, and those that peers change meanwhile: neither is lost, and
/// nothing is written while it runs.
#[tokio::test]
async fn nothing_is_written_while_git_runs() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let mut peer = Document::load(&actor.files.doc_mut().save_copy());
    assert!(start_git(&mut actor, true));
    assert!(!start_git(&mut actor, true), "one after the other");
    let _ = peer.update_text("made during Git", &RelativePath::new("new"));
    let _ = peer.update_text("content1 and more", &RelativePath::new("file1"));
    peer.remove_file(&RelativePath::new("sub/file3"));
    sync_with(&mut actor, &mut peer);
    actor.settle();
    assert_eq!(on_disk(&dir, "new"), None);
    assert_eq!(on_disk(&dir, "file1").as_deref(), Some("content1"));
    std::fs::write(dir.path().join("file1"), "Git and content1").unwrap();
    std::fs::write(dir.path().join("sub/file3"), "content3 by Git").unwrap();
    // The watcher sees what Git writes: it is half of it.
    let file_path = dir.path().join("file1");
    let event_type = WatcherEventType::Changed;
    actor.handle(DocMessage::FromWatcher(WatcherEvent {
        file_path,
        event_type,
    }));
    actor.settle();
    assert_eq!(actor.text("file1"), Some("content1 and more"));
    finish_git(&mut actor).unwrap();
    for (path, text) in [
        ("file1", "Git and content1 and more"),
        ("new", "made during Git"),
        ("sub/file3", "content3 by Git"),
    ] {
        assert_eq!(actor.text(path), Some(text));
        assert_eq!(on_disk(&dir, path).as_deref(), Some(text));
    }
}

// A forwarded Git command that only reads files (a diff in a pager can stay open for hours) must
// not hold back writes of other people's edits: with it running, the shared file was stale on disk
// and every `agent-edit` found the daemon's text different from the disk's and was rejected.
#[tokio::test]
async fn a_read_only_git_command_does_not_defer_file_writes() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    assert!(start_git(&mut actor, false));
    actor.put("file1", "content1 and a peer's edit");
    actor.settle();
    assert_eq!(
        on_disk(&dir, "file1").as_deref(),
        Some("content1 and a peer's edit")
    );
}

/// Whoever asked for a Git command is gone before it may start: nobody will tell of its end, so
/// files are still written.
#[tokio::test]
async fn a_git_command_that_nobody_waits_for_holds_nothing_back() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    std::fs::write(dir.path().join("file2"), "not quiet yet").unwrap();
    actor.handle(DocMessage::RescanFiles);
    let mut response = ask(&mut actor, |response_tx| DocMessage::GitStarted {
        heads: vec![],
        defer: true,
        response_tx,
    });
    assert!(response.try_recv().is_err(), "the file does not count yet");
    drop(response);
    actor.settle();
    assert!(!actor.files.is_paused());
}

/// Git's caller gets the changes that were on the disk when it asked, though they count only once
/// they are quiet; a program that writes all the time holds it up for a limited time.
#[tokio::test]
async fn git_waits_until_the_files_are_quiet_but_not_forever() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let heads = |response_tx| DocMessage::GitHeads { response_tx };
    let before = ask(&mut actor, heads)
        .try_recv()
        .expect("nothing to wait for");
    std::fs::write(dir.path().join("file1"), "content1 changed").unwrap();
    let mut response = ask(&mut actor, heads);
    assert!(response.try_recv().is_err());
    actor.settle();
    assert_ne!(response.try_recv().expect("answered"), before);
    assert_eq!(actor.text("file1"), Some("content1 changed"));

    let started = actor.now();
    let mut response = ask(&mut actor, heads);
    let mut n = 0;
    while response.try_recv().is_err() {
        n += 1;
        // An empty file never counts as long as it changes.
        std::fs::write(dir.path().join("file2"), if n % 2 == 0 { "" } else { "x" }).unwrap();
        std::fs::write(dir.path().join("file2"), "").unwrap();
        std::thread::sleep(Duration::from_millis(2));
        actor.handle(DocMessage::RescanFiles);
        actor.pass(Duration::from_millis(150));
        assert!(actor.now() - started < MAX_WAIT + Duration::from_secs(1));
    }
    assert_eq!(actor.text("file2"), Some("content2"));
}

#[tokio::test]
async fn opening_missing_file_during_git_requires_retry_without_creating_it() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let _reader = connect_test_editor(&mut actor, 1);
    assert!(start_git(&mut actor, true));
    let request = open_with(&uri_of(&actor, "new-file"), "new content");
    let error = actor
        .react_to_message_from_editor(1, &request)
        .expect_err("Git owns disk writes");
    assert!(error.message.contains("retry opening"));
    assert!(!dir.path().join("new-file").exists());
    finish_git(&mut actor).unwrap();
    actor
        .react_to_message_from_editor(1, &request)
        .expect("retry open after Git");
    actor.settle();
    assert_eq!(on_disk(&dir, "new-file").as_deref(), Some("new content"));
}

#[tokio::test]
async fn binary_round_trip_requires_editor_reopen() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (uri, mut reader) = open_test_editor(&mut actor, &RelativePath::new("file1"));
    for content in [&[0xff][..], b"different text"] {
        std::fs::write(dir.path().join("file1"), content).unwrap();
        actor.handle(DocMessage::RescanFiles);
        actor.settle();
        // Neither edits the replacement, nor reports a successful save.
        request(&mut actor, 1, 1, insert_at_start(&uri, 0, "Q"));
        let answers: Vec<_> = received(&mut actor, &mut reader)
            .iter()
            .filter_map(answered)
            .collect();
        assert!(answers.contains(&(1, false)), "{answers:?}");
        assert!(!save(&mut actor, &mut reader, &uri));
        assert_eq!(std::fs::read(dir.path().join("file1")).unwrap(), content);
    }
    assert_eq!(actor.text("file1"), Some("different text"));
    request(&mut actor, 1, 2, open_with(&uri, "different text"));
    assert!(save(&mut actor, &mut reader, &uri));
}

/// While the document cannot be saved, a save by the user says so at once, the file stays as it is,
/// and the editor can try again.
#[tokio::test]
async fn failed_save_returns_error_and_can_be_retried() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (uri, mut reader) = open_test_editor(&mut actor, &RelativePath::new("file1"));
    received(&mut actor, &mut reader);
    actor.files.fail_saves = true;
    request(&mut actor, 1, 1, insert_at_start(&uri, 0, "typed "));
    request(
        &mut actor,
        1,
        2,
        EditorProtocolMessageFromEditor::Save { uri: uri.clone() },
    );
    let answers: Vec<_> = received(&mut actor, &mut reader)
        .iter()
        .filter_map(answered)
        .collect();
    assert_eq!(answers, [(2, false)], "the edit is not answered");
    actor.settle();
    assert_eq!(on_disk(&dir, "file1").as_deref(), Some("content1"));
    assert_eq!(actor.text("file1"), Some("typed content1"));
    actor.files.fail_saves = false;
    assert!(save(&mut actor, &mut reader, &uri));
    assert_eq!(on_disk(&dir, "file1").as_deref(), Some("typed content1"));
}

/// A file that cannot be written: a save says why, and Git, which would read the old text, does not
/// run. Files that nobody has open do not hold Git up. It is written once that works again, without
/// any event, and never taken for deleted meanwhile.
#[cfg(unix)]
#[tokio::test]
async fn a_file_that_cannot_be_written_is_told_and_retried() {
    use std::os::unix::fs::PermissionsExt;
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (uri, mut reader) = {
        let uri = uri_of(&actor, "sub/file3");
        let reader = connect_test_editor(&mut actor, 1);
        request(&mut actor, 1, 0, open_with(&uri, "content3"));
        (uri, reader)
    };
    let allow = |mode| {
        let mode = std::fs::Permissions::from_mode(mode);
        std::fs::set_permissions(dir.path().join("sub"), mode).unwrap();
    };
    allow(0o555);
    if std::fs::File::create(dir.path().join("sub/probe")).is_ok() {
        return; // permissions not enforced (e.g. running as root)
    }
    actor.put("sub/from_peer", "peer text");
    actor.settle();
    actor.handle(DocMessage::FromWatcher(WatcherEvent {
        file_path: dir.path().join("sub/from_peer"),
        event_type: WatcherEventType::Removed,
    }));
    actor.handle(DocMessage::RescanFiles);
    actor.settle();
    assert_eq!(actor.text("sub/from_peer"), Some("peer text"));
    assert!(start_git(&mut actor, true), "nobody edits that file");
    finish_git(&mut actor).unwrap();

    request(&mut actor, 1, 1, insert_at_start(&uri, 0, "typed "));
    actor.settle();
    assert!(!save(&mut actor, &mut reader, &uri));
    let mut response = ask(&mut actor, |response_tx| DocMessage::GitStarted {
        heads: vec![],
        defer: true,
        response_tx,
    });
    actor.settle();
    let refusal = response.try_recv().expect("answered").expect_err("fails");
    assert!(refusal.to_string().contains("file3"), "{refusal:#}");
    allow(0o755);
    actor.settle();
    assert_eq!(on_disk(&dir, "sub/from_peer").as_deref(), Some("peer text"));
    assert_eq!(
        on_disk(&dir, "sub/file3").as_deref(),
        Some("typed content3")
    );
    assert!(save(&mut actor, &mut reader, &uri));
}

/// The real loop: without any message, what waits is done in time, and a daemon that stops in order
/// has it all saved.
#[tokio::test]
async fn the_loop_does_what_waits_and_stops_in_order() {
    let dir = setup_filesystem_for_testing();
    let config = AppConfig {
        base_dir: dir.path().to_path_buf(),
        ..Default::default()
    };
    let document = DocumentActorHandle::new(&config, true, true).expect("starts");
    // The first answer comes when the files are shared.
    let (id, has_files) = document.history_id().await;
    assert!(id.is_some() && has_files);
    assert!(
        DocumentActorHandle::new(&config, false, true).is_err(),
        "the second one"
    );
    std::fs::write(dir.path().join("file1"), "changed").unwrap();
    document.send_message(DocMessage::RescanFiles).await;
    sleep(Duration::from_millis(400)).await;
    let (response_tx, stopped) = oneshot::channel();
    document.send_message(DocMessage::Stop(response_tx)).await;
    assert!(stopped.await.is_err(), "it only ends");
    let saved = crate::store::read_document(dir.path()).expect("saved");
    let saved = Document::load(&saved);
    let text = saved
        .current_file_content(&RelativePath::new("file1"))
        .cloned();
    assert_eq!(text, Some(document::Content::String("changed".into())));
}

/// The daemon stops: the document's task is dropped while other tasks still run. A
/// message one of them sends then is dropped, where it used to panic.
#[test]
fn a_message_for_a_stopped_document_task_is_dropped() {
    let dir = setup_filesystem_for_testing();
    let runtime = || {
        tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .expect("a runtime")
    };
    let app_config = AppConfig {
        base_dir: dir.path().to_path_buf(),
        ..Default::default()
    };
    let stopping = runtime();
    let handle = stopping.block_on(async { DocumentActorHandle::new(&app_config, true, true) });
    drop(stopping);
    runtime().block_on(handle.expect("starts").send_message(DocMessage::RandomEdit));
}

/// `conn_core` per-editor sessions with three editors: two on one file, one on another.
#[tokio::test]
async fn three_editors_keep_their_own_sessions() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (a, b) = (RelativePath::new("file1"), RelativePath::new("file2"));
    let (uri_a, uri_b) = (uri_of(&actor, "file1"), uri_of(&actor, "file2"));
    let mut readers = vec![];
    for (id, uri, content) in [
        (1, &uri_a, "content1"),
        (2, &uri_a, "content1"),
        (3, &uri_b, "content2"),
    ] {
        readers.push(connect_test_editor(&mut actor, id));
        request(&mut actor, id, 0, open_with(uri, content));
    }
    let owns = |actor: &DocumentActor, id: EditorId, path: &RelativePath| {
        actor.editor_connections[&id].owns(path)
    };
    // Editor 1's edit is out of range: only editor 1 forgets `file1`.
    let bad = EditorProtocolMessageFromEditor::Edit {
        uri: uri_a.clone(),
        revision: 0,
        delta: crate::types::factories::ed_delta_single((5, 0), (5, 0), "x"),
        session: None,
        n: None,
    };
    request(&mut actor, 1, 1, bad);
    assert!(!owns(&actor, 1, &a) && owns(&actor, 2, &a) && owns(&actor, 3, &b));
    // Editor 2's session still works, and its text is in the file while it is open.
    request(&mut actor, 2, 1, insert_at_start(&uri_a, 0, "X"));
    actor.settle();
    assert_eq!(on_disk(&dir, "file1").as_deref(), Some("Xcontent1"));
    actor.handle(DocMessage::CloseEditorConnection(2));
    assert!(owns(&actor, 3, &b));
    assert_eq!(
        received(&mut actor, &mut readers[2]).len(),
        1,
        "nothing of the other file"
    );
}

/// The file is deleted while editors have it open, by a peer or on the disk: it stays deleted, and
/// their text goes. Typing or saving makes it anew, for all of them; so does another program.
/// A look and a write for each of many messages would take longer than the messages.
#[test]
fn files_wait_for_waiting_messages_but_not_long() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (tx, rx) = mpsc::channel(1);
    actor.doc_message_rx = rx;
    tx.try_send(DocMessage::RescanFiles).expect("has room");
    for n in 1..=3 {
        actor.put("file1", &format!("content1 {n}"));
        actor.handle_message(None);
        assert_eq!(on_disk(&dir, "file1").as_deref(), Some("content1"));
        actor.ahead += MAX_BEHIND / 4;
    }
    actor.ahead += MAX_BEHIND / 4;
    actor.handle_message(None);
    assert_eq!(on_disk(&dir, "file1").as_deref(), Some("content1 3"));
    actor.put("file1", "content1 4");
    let _ = actor.doc_message_rx.try_recv().expect("waits");
    actor.handle_message(None);
    assert_eq!(on_disk(&dir, "file1").as_deref(), Some("content1 4"));
}

/// An editor that was away sends all that was typed at once, and others typed too. It ignores all that
/// crosses its edits and gets it again, each time as one edit.
#[tokio::test]
async fn edits_that_cross_are_sent_again_as_one() {
    const N: usize = 40;
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let uri = uri_of(&actor, "file1");
    let mut editor = connect_test_editor(&mut actor, 1);
    request(&mut actor, 1, 0, open_with(&uri, "content1"));
    let mut other = connect_test_editor(&mut actor, 2);
    request(&mut actor, 2, 0, open_with(&uri, "content1"));
    for n in 1..=N {
        request(&mut actor, 2, n, insert_at_start(&uri, 0, "o"));
        received(&mut actor, &mut other);
    }
    received(&mut actor, &mut editor);

    let mut edits = vec![];
    for n in 1..=N {
        request(&mut actor, 1, n, insert_at_start(&uri, 0, "e"));
        edits.extend(
            received(&mut actor, &mut editor)
                .into_iter()
                .filter_map(|message| match message {
                    OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit {
                        revision,
                        delta,
                        ..
                    }) => Some((revision, delta)),
                    _ => None,
                }),
        );
    }
    assert_eq!(edits.len(), N, "one for each edit of the editor");
    let (revision, delta) = edits.pop().expect("the last one");
    assert_eq!(revision, N);
    assert_eq!(delta.0.len(), 1);
    assert_eq!(delta.0[0].replacement, "o".repeat(N));

    // It counts as one edit that the editor now has.
    request(&mut actor, 1, N + 1, insert_at_start(&uri, 1, "e"));
    let text = format!("e{}{}content1", "o".repeat(N), "e".repeat(N));
    assert_eq!(
        actor.current_file_content(&RelativePath::new("file1")),
        Some(&document::Content::String(text))
    );
    let edits = received(&mut actor, &mut editor);
    assert!(
        edits
            .iter()
            .all(|it| matches!(it, OutgoingMessage::Response(_))),
        "nothing crossed: {edits:?}"
    );
}

/// On a Mac or a busy computer. In between a peer types, and the daemon may be killed: the next one
/// looks at all files itself, and still gets the old news.
#[test]
fn news_of_a_changed_file_comes_6_s_late() {
    for (peer_types, is_killed) in [(false, false), (true, false), (false, true), (true, true)] {
        let label = format!("peer types: {peer_types}, killed: {is_killed}");
        let dir = tempdir().unwrap();
        set_actor_id(&dir, "0123456789abcdef");
        std::fs::write(dir.path().join("f"), "one\n").unwrap();
        let mut actor = started(&dir);
        let news = || {
            DocMessage::FromWatcher(WatcherEvent {
                file_path: dir.path().join("f"),
                event_type: WatcherEventType::Changed,
            })
        };
        std::fs::write(dir.path().join("f"), "outside\none\n").unwrap();
        let mut wanted = String::from("outside\none\n");
        if peer_types {
            actor.put("f", "one\npeer\n");
            wanted += "peer\n";
        }
        for _ in 0..3 {
            actor.pass(Duration::from_secs(1));
        }
        if is_killed {
            drop(actor);
            actor = try_actor(dir.path(), true, false).expect("starts");
        }
        for _ in 0..3 {
            actor.pass(Duration::from_secs(1));
        }
        // It names what was true then, and comes twice.
        for _ in 0..2 {
            actor.handle(news());
            actor.settle();
            assert_eq!(actor.text("f"), Some(&*wanted), "{label}");
            assert_eq!(on_disk(&dir, "f").as_ref(), Some(&wanted), "{label}");
        }
    }
}

#[tokio::test]
async fn a_file_deleted_under_open_editors_comes_back_only_by_their_doing() {
    for by_peer in [false, true] {
        for back in ["typing", "saving", "outside", "opening"] {
            let dir = setup_filesystem_for_testing();
            let mut actor = started(&dir);
            let path = RelativePath::new("file1");
            let (uri, mut reader) = open_test_editor(&mut actor, &path);
            let mut other = connect_test_editor(&mut actor, 2);
            request(&mut actor, 2, 0, open_with(&uri, "content1"));
            received(&mut actor, &mut other);
            if by_peer {
                let mut peer = Document::load(&actor.files.doc_mut().save_copy());
                peer.remove_file(&path);
                sync_with(&mut actor, &mut peer);
            } else {
                std::fs::remove_file(dir.path().join("file1")).unwrap();
                actor.handle(DocMessage::RescanFiles);
            }
            actor.settle();
            assert_eq!((actor.text("file1"), on_disk(&dir, "file1")), (None, None));
            for id in [1, 2] {
                assert_eq!(actor.editor_connections[&id].server_text(&path), Some(""));
            }
            assert_eq!(received(&mut actor, &mut other).len(), 1);
            let expected = match back {
                "typing" => {
                    request(&mut actor, 1, 1, insert_at_start(&uri, 1, "new"));
                    "new"
                }
                "saving" => {
                    assert!(save(&mut actor, &mut reader, &uri));
                    ""
                }
                "outside" => {
                    std::fs::write(dir.path().join("file1"), "outside").unwrap();
                    actor.handle(DocMessage::RescanFiles);
                    "outside"
                }
                _ => {
                    let _third = connect_test_editor(&mut actor, 3);
                    request(&mut actor, 3, 0, open_with(&uri, "opened"));
                    "opened"
                }
            };
            actor.settle();
            assert_eq!(actor.text("file1"), Some(expected), "{back}");
            assert_eq!(on_disk(&dir, "file1").as_deref(), Some(expected), "{back}");
            for id in [1, 2] {
                assert_eq!(
                    actor.editor_connections[&id].server_text(&path),
                    Some(expected)
                );
            }
        }
    }
}

/// The save that first notices the deletion says what happened.
#[tokio::test]
async fn a_save_of_a_file_just_deleted_says_so() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (uri, mut reader) = open_test_editor(&mut actor, &RelativePath::new("file1"));
    received(&mut actor, &mut reader);
    std::fs::remove_file(dir.path().join("file1")).unwrap();
    request(
        &mut actor,
        1,
        1,
        EditorProtocolMessageFromEditor::Save { uri },
    );
    actor.settle();
    let messages = received(&mut actor, &mut reader);
    assert!(
        format!("{messages:?}").contains("was deleted"),
        "{messages:?}"
    );
}

/// An editor asks a daemon that was started anew which of its edits arrived: the store knows.
#[tokio::test]
async fn an_editor_learns_after_a_restart_which_edits_arrived() {
    let dir = setup_filesystem_for_testing();
    let uri = uri_of(&started(&dir), "file1");
    let open = |session: &str, content: &str| EditorProtocolMessageFromEditor::Open {
        uri: uri.clone(),
        content: content.into(),
        saves_file: false,
        daemon_writes: true,
        session: Some(session.into()),
        version: None,
    };
    let edit = |n| EditorProtocolMessageFromEditor::Edit {
        uri: uri.clone(),
        revision: 0,
        delta: crate::types::factories::ed_delta_single((0, 0), (0, 0), "x"),
        session: Some("typed".into()),
        n: Some(n),
    };
    let applied = |session: &str| EditorProtocolMessageFromEditor::Applied {
        uri: uri.clone(),
        session: session.into(),
        version: false,
    };
    {
        let mut actor = started(&dir);
        let _readers = [
            connect_test_editor(&mut actor, 1),
            connect_test_editor(&mut actor, 2),
        ];
        request(&mut actor, 1, 0, open("typed", "content1"));
        request(&mut actor, 1, 1, edit(1));
        request(&mut actor, 1, 2, edit(2));
        request(&mut actor, 2, 0, open("opened", "xxcontent1"));
        actor.settle();
        // Applied, but not saved: neither is told, so the editor must hear that it is missing.
        actor.files.fail_saves = true;
        request(&mut actor, 1, 3, edit(3));
    }
    let mut actor = started(&dir);
    let mut reader = connect_test_editor(&mut actor, 1);
    for (id, session) in ["typed", "opened", "never"].into_iter().enumerate() {
        request(&mut actor, 1, id, applied(session));
    }
    // It was answered: a late `open` or edit of it changes nothing.
    request(&mut actor, 1, 3, open("typed", "xxcontent1"));
    request(&mut actor, 1, 4, open("never", "xxcontent1"));
    request(&mut actor, 1, 5, edit(3));
    let answers = received(&mut actor, &mut reader);
    let applied: Vec<_> = (answers.iter())
        .filter_map(|message| match message {
            OutgoingMessage::Response(JSONRPCResponse::RequestSuccess { result, .. }) => {
                Some(result["n"].as_u64())
            }
            _ => None,
        })
        .collect();
    assert_eq!(applied, [Some(2), Some(0), None], "{answers:?}");
    let refused = answers
        .iter()
        .filter_map(answered)
        .filter(|(_, is_ok)| !is_ok);
    assert_eq!(refused.count(), 3);
    assert_eq!(actor.text("file1"), Some("xxcontent1"));
    // Opening the file says that the answers came: they are forgotten for good.
    request(&mut actor, 1, 6, open("next", "xxcontent1"));
    actor.settle();
    drop(actor);
    let actor = started(&dir);
    assert_eq!(actor.files.applied("typed"), None);
    assert_eq!(actor.files.applied("next"), Some(0));
}

/// The editor's end of its queue, as its writer task uses it.
struct EditorReader {
    id: EditorId,
    asked: Option<oneshot::Receiver<Vec<OutgoingMessage>>>,
    disconnected: bool,
}

fn connect_test_editor(actor: &mut DocumentActor, id: EditorId) -> EditorReader {
    actor.handle(DocMessage::NewEditorConnection(id));
    let (response_tx, response) = oneshot::channel();
    actor.handle(DocMessage::NextForEditor(id, response_tx));
    EditorReader {
        id,
        asked: Some(response),
        disconnected: false,
    }
}

/// Everything that an editor can read now.
fn received(actor: &mut DocumentActor, reader: &mut EditorReader) -> Vec<OutgoingMessage> {
    let mut messages = vec![];
    while !reader.disconnected {
        let asked = reader.asked.get_or_insert_with(|| {
            let (response_tx, response) = oneshot::channel();
            actor.handle(DocMessage::NextForEditor(reader.id, response_tx));
            response
        });
        match asked.try_recv() {
            Ok(batch) => messages.extend(batch),
            Err(oneshot::error::TryRecvError::Empty) => break,
            Err(oneshot::error::TryRecvError::Closed) => reader.disconnected = true,
        }
        reader.asked = None;
    }
    messages
}

fn open_test_editor(actor: &mut DocumentActor, path: &RelativePath) -> (String, EditorReader) {
    let uri = absolute(actor, path).to_file_uri().to_string();
    let reader = connect_test_editor(actor, 1);
    actor
        .react_to_message_from_editor(
            1,
            &EditorProtocolMessageFromEditor::Open {
                uri: uri.clone(),
                content: "content1".into(),
                saves_file: false,
                daemon_writes: true,
                session: None,
                version: None,
            },
        )
        .expect("open");
    (uri, reader)
}

#[tokio::test]
async fn cursor_removal_round_trips_between_peers() -> Result<()> {
    use crate::peer::sync::PeerMessage;
    use crate::types::{Position, Range};

    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (outbox, _alive) = PeerOutbox::new();
    actor.handle(DocMessage::NewPeer(0, outbox));
    let id = String::from("editor");
    let path = RelativePath::new("file1");
    actor.ephemeral_states.insert(
        id.clone(),
        EphemeralMessage {
            cursor_id: id.clone(),
            sequence_number: 7,
            cursor_state: CursorState {
                name: Some("Ann".into()),
                file_path: path.clone(),
                ranges: vec![Range {
                    start: Position::default(),
                    end: Position::default(),
                }],
            },
        },
    );
    actor.maybe_delete_cursor_position(&id);
    let mut sent = actor.peers.get_mut(&0).context("connected")?.take();
    assert_eq!(sent.len(), 1);
    let bytes = postcard::to_allocvec(&PeerMessage::Ephemeral(sent.remove(0)))?;
    let PeerMessage::Ephemeral(clear) = postcard::from_bytes(&bytes)? else {
        anyhow::bail!("Expected a cursor update");
    };
    assert_eq!(clear.cursor_id, id);
    assert_eq!(clear.sequence_number, 8);
    assert_eq!(clear.cursor_state.file_path, path);
    assert_eq!(clear.cursor_state.ranges, [] as [Range; 0]);
    actor.maybe_delete_cursor_position(&id);
    assert!(actor.peers[&0].is_empty());
    Ok(())
}

/// After a reconnection the other's cursor was missing until its owner moved it.
#[tokio::test]
async fn a_new_peer_gets_the_cursors_of_this_daemons_editors() {
    use crate::types::{Position, Range};

    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    actor.handle(DocMessage::NewEditorConnection(1));
    let here = actor.cursor_id(1);
    for cursor_id in [here.clone(), "of-someone-who-left".into()] {
        actor.ephemeral_states.insert(
            cursor_id.clone(),
            EphemeralMessage {
                cursor_id,
                sequence_number: 7,
                cursor_state: CursorState {
                    name: Some("Ann".into()),
                    file_path: RelativePath::new("file1"),
                    ranges: vec![Range {
                        start: Position::default(),
                        end: Position::default(),
                    }],
                },
            },
        );
    }
    let (outbox, _alive) = PeerOutbox::new();
    actor.handle(DocMessage::NewPeer(0, outbox));
    let sent = actor.peers.get_mut(&0).expect("connected").take();
    let owners: Vec<_> = sent.into_iter().map(|cursor| cursor.cursor_id).collect();
    assert_eq!(owners, [here]);
}

/// A peer chooses the path of its cursor. Cursors at paths that name no shared file
/// (`..`, absolute, empty) reached `expect` in the editor connection and crashed every
/// daemon with an editor open.
#[tokio::test]
async fn a_peers_cursor_at_an_invalid_path_does_not_crash_the_daemon() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let (_uri, mut reader) = open_test_editor(&mut actor, &RelativePath::new("file1"));
    for (n, path) in ["../x", "/etc/passwd", "", "a/./b", "a//b"]
        .into_iter()
        .enumerate()
    {
        actor.handle(DocMessage::ReceiveEphemeral(EphemeralMessage {
            cursor_id: "peer".into(),
            sequence_number: n,
            cursor_state: CursorState {
                name: None,
                file_path: RelativePath::new(path),
                ranges: vec![],
            },
        }));
    }
    // A valid cursor still reaches the editor.
    actor.handle(DocMessage::ReceiveEphemeral(EphemeralMessage {
        cursor_id: "peer".into(),
        sequence_number: 99,
        cursor_state: CursorState {
            name: None,
            file_path: RelativePath::new("file1"),
            ranges: vec![],
        },
    }));
    let received = format!("{:?}", received(&mut actor, &mut reader));
    assert_eq!(received.matches("Cursor {").count(), 1, "{received}");
}

/// The number of the request that `message` answers, and whether with success.
fn answered(message: &OutgoingMessage) -> Option<(usize, bool)> {
    match message {
        OutgoingMessage::Response(JSONRPCResponse::RequestSuccess {
            id: JSONRPCId::Usize(id),
            ..
        }) => Some((*id, true)),
        OutgoingMessage::Response(JSONRPCResponse::RequestError {
            id: Some(JSONRPCId::Usize(id)),
            ..
        }) => Some((*id, false)),
        _ => None,
    }
}

fn request(
    actor: &mut DocumentActor,
    editor_id: EditorId,
    id: usize,
    payload: EditorProtocolMessageFromEditor,
) {
    let id = JSONRPCId::Usize(id);
    actor.handle(DocMessage::FromEditor(
        editor_id,
        IncomingMessage::Request { id, payload },
    ));
}

fn insert_at_start(uri: &str, revision: usize, text: &str) -> EditorProtocolMessageFromEditor {
    EditorProtocolMessageFromEditor::Edit {
        uri: uri.into(),
        revision,
        delta: crate::types::factories::ed_delta_single((0, 0), (0, 0), text),
        session: None,
        n: None,
    }
}

fn saved_text(dir: &TempDir, path: &RelativePath) -> Option<document::Content> {
    let saved = crate::store::read_document(dir.path()).expect("a saved document");
    Document::load(&saved).current_file_content(path).cloned()
}

/// While the document cannot be saved, an edit is not answered, nor does a later message confirm
/// it silently (an editor takes a daemon's edit for the confirmation of its own); only the user's
/// own save is refused at once. When saving works again, everything arrives in its order.
#[tokio::test]
async fn an_edit_is_answered_once_it_is_saved() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let path = RelativePath::new("file1");
    let (uri, mut reader) = open_test_editor(&mut actor, &path);
    actor.files.fail_saves = true;
    request(&mut actor, 1, 7, insert_at_start(&uri, 0, "typed "));
    std::fs::write(dir.path().join("file1"), "content1 outside").expect("outside write");
    actor.handle(DocMessage::RescanFiles);
    assert_eq!(received(&mut actor, &mut reader), vec![]);
    let save = EditorProtocolMessageFromEditor::Save { uri };
    request(&mut actor, 1, 8, save);
    let refused = received(&mut actor, &mut reader);
    assert_eq!(
        refused.iter().map(answered).collect::<Vec<_>>(),
        [Some((8, false))]
    );

    actor.files.fail_saves = false;
    actor.settle();
    let messages = received(&mut actor, &mut reader);
    assert_eq!(answered(&messages[0]), Some((7, true)), "{messages:?}");
    assert!(
        matches!(
            &messages[1..],
            [OutgoingMessage::Notification(
                EditorProtocolMessageToEditor::Edit { revision: 1, .. }
            )]
        ),
        "{messages:?}"
    );
    let expected = document::Content::String("typed content1 outside".into());
    assert_eq!(saved_text(&dir, &path), Some(expected));
}

/// An editor that does not read is disconnected, and only it: it can still read the answer to each
/// of its edits that the document has, and what it sends afterwards is neither applied nor answered.
#[tokio::test]
async fn an_editor_that_does_not_read_is_disconnected_with_all_its_answers() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let path = RelativePath::new("file1");
    let (uri, mut other) = open_test_editor(&mut actor, &path);
    let mut stopped = connect_test_editor(&mut actor, 2);
    let open = EditorProtocolMessageFromEditor::Open {
        uri: uri.clone(),
        content: "content1".into(),
        saves_file: false,
        daemon_writes: true,
        session: None,
        version: None,
    };
    request(&mut actor, 2, 0, open);
    actor.app_config.max_waiting_bytes = Some(1000);
    let mut n_applied = 0;
    for n in 1..=100 {
        request(&mut actor, 2, n, insert_at_start(&uri, 0, "x"));
        if !received(&mut actor, &mut other).is_empty() {
            n_applied = n;
        }
    }
    assert!((2..100).contains(&n_applied), "{n_applied}");
    assert!(!actor.editor_connections.contains_key(&2));
    assert!(actor.editor_connections.contains_key(&1));
    let answers: Vec<_> = received(&mut actor, &mut stopped)
        .iter()
        .filter_map(answered)
        .collect();
    assert_eq!(
        answers,
        (0..=n_applied).map(|n| (n, true)).collect::<Vec<_>>()
    );
    assert!(stopped.disconnected);
    actor.assert_file_content(&path, &format!("{}content1", "x".repeat(n_applied)));
    request(&mut actor, 1, 1, insert_at_start(&uri, n_applied, "y"));
    assert!(
        received(&mut actor, &mut other)
            .iter()
            .any(|message| answered(message) == Some((1, true)))
    );
}

/// A peer is given the newest cursor of each person, and only once the text it stands in is saved
/// and on the way.
#[tokio::test]
async fn a_cursor_waits_until_its_text_could_be_saved() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let path = RelativePath::new("file1");
    let (outbox, alive) = PeerOutbox::new();
    actor.handle(DocMessage::NewPeer(1, outbox));
    let mut peer = Document::default();
    let (mut state, mut peer_state) = (SyncState::new(), SyncState::new());
    let mut ask = |actor: &mut DocumentActor| {
        let (response_tx, mut response) = oneshot::channel();
        actor.handle(DocMessage::GenerateSyncMessage {
            peer_id: 1,
            state: std::mem::replace(&mut state, SyncState::new()),
            response_tx,
        });
        let (new_state, text, cursors) = response.try_recv().expect("answered");
        state = new_state;
        let cursors: Vec<usize> = cursors.iter().map(|c| c.sequence_number).collect();
        let sent = text.is_some();
        if let Some(text) = text {
            let _ = peer.receive_sync_message_log_patches(text, &mut peer_state);
        }
        if let Some(reply) = peer.generate_sync_message(&mut peer_state) {
            let (response_tx, mut response) = oneshot::channel();
            actor.handle(DocMessage::ReceiveSyncMessage {
                message: reply,
                state: std::mem::replace(&mut state, SyncState::new()),
                response_tx,
            });
            state = response.try_recv().expect("answered");
        }
        (sent, cursors)
    };
    while ask(&mut actor).0 {}

    let mut ping = actor.doc_changed_ping_tx.subscribe();
    actor.files.fail_saves = true;
    actor
        .files
        .doc_mut()
        .update_text("content1 and more", &path);
    for sequence_number in 1..=3 {
        actor.handle(DocMessage::ReceiveEphemeral(EphemeralMessage {
            cursor_id: "typist".into(),
            sequence_number,
            cursor_state: CursorState {
                name: None,
                file_path: path.clone(),
                ranges: vec![],
            },
        }));
        assert_eq!(ask(&mut actor), (false, vec![]));
    }
    actor.files.fail_saves = false;
    while ping.try_recv() != Err(broadcast::error::TryRecvError::Empty) {}
    actor.settle();
    assert_ne!(
        ping.try_recv(),
        Err(broadcast::error::TryRecvError::Empty),
        "nobody asks for the text once it is saved"
    );
    assert_eq!(ask(&mut actor), (true, vec![3]));
    assert_eq!(ask(&mut actor).1, Vec::<usize>::new());
    drop(alive);
    actor.handle(DocMessage::RescanFiles);
    assert!(actor.peers.is_empty(), "the peer is gone");
}

/// However often an editor that does not read gets the same person's cursor, only the newest waits.
#[tokio::test]
async fn cursors_do_not_pile_up_for_an_editor_that_does_not_read() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    actor.app_config.max_waiting_bytes = Some(1000);
    let mut stopped = connect_test_editor(&mut actor, 1);
    for sequence_number in 1..=1000 {
        actor.handle(DocMessage::ReceiveEphemeral(EphemeralMessage {
            cursor_id: "typist".into(),
            sequence_number,
            cursor_state: CursorState {
                name: Some(sequence_number.to_string()),
                file_path: RelativePath::new("file1"),
                ranges: vec![],
            },
        }));
    }
    let waiting = received(&mut actor, &mut stopped);
    assert!(!stopped.disconnected);
    let names: Vec<_> = waiting
        .iter()
        .map(|message| match message {
            OutgoingMessage::Notification(EditorProtocolMessageToEditor::Cursor {
                name, ..
            }) => name.as_deref(),
            _ => panic!("{waiting:?}"),
        })
        .collect();
    // The writer had taken the first one.
    assert_eq!(names, [Some("1"), Some("1000")]);
}

/// An editor that ends its side of the connection right after an edit, as `agent-edit` could, still
/// gets the answer; one that cannot be written to is forgotten.
#[tokio::test]
async fn an_editor_that_sends_no_more_still_gets_its_answers() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    for id in [1, 2] {
        let mut reader = connect_test_editor(&mut actor, id);
        for n in 0..3 {
            request(
                &mut actor,
                id,
                n,
                EditorProtocolMessageFromEditor::DaemonWriter { named_edits: false },
            );
        }
        actor.handle(DocMessage::CloseEditorConnection(id));
        if id == 1 {
            let answers: Vec<_> = received(&mut actor, &mut reader)
                .iter()
                .filter_map(answered)
                .collect();
            assert_eq!(answers, [(0, true), (1, true), (2, true)]);
        } else {
            assert_eq!(actor.editor_outboxes.len(), 1);
            actor.handle(DocMessage::LostEditor(id));
        }
        assert!(actor.editor_outboxes.is_empty());
    }
}

/// An editor whose client died learns which of its edits the document has, once they are saved, and
/// what the dead client still had on the way changes nothing after that.
#[tokio::test]
async fn an_editor_learns_which_edits_arrived_before_its_client_died() {
    let dir = setup_filesystem_for_testing();
    let mut actor = started(&dir);
    let path = RelativePath::new("file1");
    let uri = absolute(&actor, &path).to_file_uri().to_string();
    let open = |session: &str| EditorProtocolMessageFromEditor::Open {
        uri: uri.clone(),
        content: "content1".into(),
        saves_file: false,
        daemon_writes: true,
        session: Some(session.into()),
        version: None,
    };
    let edit = |edit_n: u64, text: &str| EditorProtocolMessageFromEditor::Edit {
        uri: uri.clone(),
        revision: 0,
        delta: crate::types::factories::ed_delta_single((0, 0), (0, 0), text),
        session: Some("s".into()),
        n: Some(edit_n),
    };
    let applied = |session: &str| EditorProtocolMessageFromEditor::Applied {
        uri: uri.clone(),
        session: session.into(),
        version: true,
    };
    let results = |messages: &[OutgoingMessage]| -> Vec<serde_json::Value> {
        messages
            .iter()
            .filter_map(|message| match message {
                OutgoingMessage::Response(JSONRPCResponse::RequestSuccess { result, .. }) => {
                    Some(result.clone())
                }
                _ => None,
            })
            .collect()
    };
    let text = |actor: &DocumentActor| match actor.current_file_content(&path) {
        Some(document::Content::String(text)) => text.clone(),
        other => panic!("{other:?}"),
    };
    let _dead = connect_test_editor(&mut actor, 1);
    let mut alive = connect_test_editor(&mut actor, 2);
    request(
        &mut actor,
        2,
        1,
        EditorProtocolMessageFromEditor::DaemonWriter { named_edits: true },
    );
    assert_eq!(
        results(&received(&mut actor, &mut alive)),
        [serde_json::json!({"namedEdits": 1})]
    );
    request(&mut actor, 1, 1, open("s"));
    request(&mut actor, 1, 2, edit(1, "a"));
    actor.files.fail_saves = true;
    request(&mut actor, 1, 3, edit(2, "b"));
    request(&mut actor, 2, 2, applied("s"));
    assert!(
        received(&mut actor, &mut alive).is_empty(),
        "edit 2 is not saved yet"
    );
    actor.files.fail_saves = false;
    actor.settle();
    actor.handle(DocMessage::RescanFiles);
    // With the version of the text after that edit, which nothing came to since.
    let heads = actor.files.doc_mut().get_heads();
    let heads: Vec<String> = heads.iter().map(ToString::to_string).collect();
    let version = serde_json::json!({"ahead": [], "heads": heads});
    assert_eq!(
        results(&received(&mut actor, &mut alive)),
        [serde_json::json!({"n": 2, "version": version})]
    );

    request(&mut actor, 1, 4, edit(3, "c"));
    request(&mut actor, 2, 3, applied("unread"));
    assert_eq!(
        results(&received(&mut actor, &mut alive)),
        [serde_json::json!({"n": null})]
    );
    request(&mut actor, 1, 5, open("unread"));
    assert_eq!(text(&actor), "bacontent1");
    assert!(!actor.editor_connections[&1].owns(&path));
}

/// Of the edits of one session, one that comes twice or too early is refused and changes nothing.
#[tokio::test]
async fn a_named_edit_out_of_turn_changes_nothing() {
    for bad_n in [1, 3] {
        let dir = setup_filesystem_for_testing();
        let mut actor = started(&dir);
        let path = RelativePath::new("file1");
        let uri = absolute(&actor, &path).to_file_uri().to_string();
        let mut reader = connect_test_editor(&mut actor, 1);
        request(
            &mut actor,
            1,
            0,
            EditorProtocolMessageFromEditor::Open {
                uri: uri.clone(),
                content: "content1".into(),
                saves_file: false,
                daemon_writes: true,
                session: Some("s".into()),
                version: None,
            },
        );
        for (id, edit_n) in [(1, 1), (2, bad_n)] {
            request(
                &mut actor,
                1,
                id,
                EditorProtocolMessageFromEditor::Edit {
                    uri: uri.clone(),
                    revision: 0,
                    delta: crate::types::factories::ed_delta_single((0, 0), (0, 0), "x"),
                    session: Some("s".into()),
                    n: Some(edit_n),
                },
            );
        }
        let answers: Vec<_> = received(&mut actor, &mut reader)
            .iter()
            .filter_map(answered)
            .collect();
        assert_eq!(answers, [(0, true), (1, true), (2, false)]);
        assert_eq!(
            actor.current_file_content(&path),
            Some(&document::Content::String("xcontent1".into()))
        );
    }
}

/// A word that stayed in a line rewritten meanwhile is not typed anew: a peer may have deleted it.
#[tokio::test]
async fn a_word_deleted_by_a_peer_stays_deleted_when_the_file_changed_while_the_daemon_was_down() {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("file1");
    let mut peer = Document::default();
    {
        let mut actor = started(&dir);
        sync_with(&mut actor, &mut peer);
        actor.put("file1", "beta alpha gamma\n");
        sync_with(&mut actor, &mut peer);
    }
    let rewritten = "QQQQQQQQQQQQQQQQQQQQ alpha RRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRRR\n";
    std::fs::write(dir.path().join("file1"), rewritten).unwrap();
    let _ = peer.update_text("beta gamma\n", &path);
    let mut actor = started(&dir);
    sync_with(&mut actor, &mut peer);
    let text = actor.text("file1").unwrap();
    assert!(!text.contains("alpha"), "{text:?}");
}

/// From the version that an `open` names, what was typed since goes where it was typed, which 2
/// texts alone do not tell. A version that the daemon does not have is compared as before.
#[tokio::test]
async fn a_named_open_is_brought_up_to_date_from_the_version_it_started_from() {
    let unknown = "0".repeat(64);
    for (names, content, place) in [("version", "a", 0), ("unknown", "aa", 2)] {
        let dir = setup_filesystem_for_testing();
        let mut actor = started(&dir);
        actor.put("file1", "aa");
        actor.settle();
        let path = RelativePath::new("file1");
        let uri = uri_of(&actor, "file1");
        let mut heads: Vec<String> = (actor.files.doc_mut().get_heads().iter())
            .map(ToString::to_string)
            .collect();
        let _first = connect_test_editor(&mut actor, 1);
        request(&mut actor, 1, 0, open_with(&uri, "aa"));
        // The file is not written while an editor has it open.
        let mut peer = Document::default();
        sync_with(&mut actor, &mut peer);
        let _ = peer.apply_delta_to_doc(&crate::types::factories::insert(0, "a"), &path);
        sync_with(&mut actor, &mut peer);
        if names == "unknown" {
            heads = vec![unknown.clone()];
        }
        let mut second = connect_test_editor(&mut actor, 2);
        // The daemon's edit since that version that the editor has not applied.
        let typed = crate::types::factories::ed_delta_single((0, 1), (0, 1), "a");
        let ahead = if names == "version" {
            vec![typed]
        } else {
            vec![]
        };
        request(
            &mut actor,
            2,
            0,
            EditorProtocolMessageFromEditor::Open {
                uri,
                content: content.into(),
                saves_file: false,
                daemon_writes: true,
                session: Some("s".into()),
                version: Some(Version { heads, ahead }),
            },
        );
        actor.settle();
        let messages = format!("{:?}", received(&mut actor, &mut second));
        let typed_there = format!("character: {place} }} }}, replacement: \"a\"");
        assert!(messages.contains(&typed_there), "{names}: {messages}");
    }
}

/// A version that an editor kept from a folder that was made anew, or from another share, is one
/// that this daemon does not have: the `open` is not refused, and compares the texts.
#[tokio::test]
async fn an_open_that_names_a_version_of_another_history_compares_the_texts() {
    let heads_of = |actor: &mut DocumentActor| -> Vec<String> {
        let heads = actor.files.doc_mut().get_heads();
        heads.iter().map(ToString::to_string).collect()
    };
    // Another share with the same file, and the same folder before its history was removed.
    let other = setup_filesystem_for_testing();
    let of_another_share = heads_of(&mut started(&other));
    let dir = setup_filesystem_for_testing();
    let before_it_was_made_anew = heads_of(&mut started(&dir));
    std::fs::remove_dir_all(dir.path().join(".teamtypev")).unwrap();
    std::fs::create_dir(dir.path().join(".teamtypev")).unwrap();
    for (id, heads) in [of_another_share, before_it_was_made_anew]
        .into_iter()
        .enumerate()
    {
        let mut actor = started(&dir);
        let uri = uri_of(&actor, "file1");
        assert!(!heads.is_empty() && heads != heads_of(&mut actor));
        let mut reader = connect_test_editor(&mut actor, 1);
        let ahead = vec![crate::types::factories::ed_delta_single(
            (0, 0),
            (0, 0),
            "y",
        )];
        request(
            &mut actor,
            1,
            0,
            EditorProtocolMessageFromEditor::Open {
                uri,
                content: "typed content1".into(),
                saves_file: false,
                daemon_writes: true,
                session: Some(format!("s{id}")),
                version: Some(Version { heads, ahead }),
            },
        );
        actor.settle();
        let messages = received(&mut actor, &mut reader);
        let answers: Vec<_> = messages.iter().filter_map(answered).collect();
        assert_eq!(answers, [(0, true)], "{messages:?}");
        // The editor is told to take out what only it has: nothing of the shared text is lost.
        assert_eq!(actor.text("file1"), Some("content1"));
        let text = actor.editor_connections[&1].server_text(&RelativePath::new("file1"));
        assert_eq!(text, Some("content1"));
    }
}

/// Before the daemon answers an `open`, it has looked at that file since its start and merged
/// what it found.
#[tokio::test]
async fn an_open_waits_for_the_text_that_its_file_holds_already() {
    let dir = setup_filesystem_for_testing();
    drop(started(&dir));
    // Typed while no daemon ran, and saved by the editor itself.
    std::fs::write(dir.path().join("file1"), "content1 typed").unwrap();
    let mut actor = try_actor(dir.path(), true, false).expect("starts");
    let uri = uri_of(&actor, "file1");
    let mut reader = connect_test_editor(&mut actor, 1);
    let open = EditorProtocolMessageFromEditor::Open {
        uri: uri.clone(),
        content: "content1 typed".into(),
        saves_file: false,
        daemon_writes: true,
        session: Some("s".into()),
        version: None,
    };
    request(&mut actor, 1, 0, open);
    // Typed on, at the end of the earlier text, before the answer.
    let more = EditorProtocolMessageFromEditor::Edit {
        uri,
        revision: 0,
        delta: crate::types::factories::ed_delta_single((0, 14), (0, 14), " on"),
        session: Some("s".into()),
        n: Some(1),
    };
    request(&mut actor, 1, 1, more);
    // Another editor and file do not wait with it.
    let mut other = connect_test_editor(&mut actor, 2);
    let open = EditorProtocolMessageFromEditor::Open {
        uri: uri_of(&actor, "file2"),
        content: "content2".into(),
        saves_file: false,
        daemon_writes: true,
        session: None,
        version: None,
    };
    request(&mut actor, 2, 2, open);
    let messages = received(&mut actor, &mut other);
    assert_eq!(
        messages.iter().filter_map(answered).count(),
        1,
        "{messages:?}"
    );
    actor.settle();
    let messages = received(&mut actor, &mut reader);
    let answers: Vec<_> = messages.iter().filter_map(answered).collect();
    assert_eq!(answers, [(0, true), (1, true)], "{messages:?}");
    let edits = messages.iter().filter(|message| {
        matches!(
            message,
            OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit { .. })
        )
    });
    assert_eq!(edits.count(), 0, "{messages:?}");
    assert_eq!(actor.text("file1"), Some("content1 typed on"));
}
