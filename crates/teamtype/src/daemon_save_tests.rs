// SPDX-License-Identifier: AGPL-3.0-or-later

#[test]
fn git_completion_preserves_files_created_in_shared_history() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("new-peer-file");
    assert!(actor.start_git(&[], true)?);
    actor.crdt_doc.update_text("created during Git", &path);
    actor.write_file(&path);
    assert!(!dir.path().join("new-peer-file").exists());
    actor.finish_git()?;
    actor.assert_file_content(&path, "created during Git");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("new-peer-file"))?,
        "created during Git"
    );
    Ok(())
}

// A forwarded Git command that only reads files (a diff in a pager can stay open for hours) must
// not hold back writes of other people's edits: with it running, the shared file was stale on disk
// and every `agent-edit` found the daemon's text different from the disk's and was rejected.
#[test]
fn a_read_only_git_command_does_not_defer_file_writes() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("shared-file");
    actor.crdt_doc.update_text("first", &path);
    actor.write_file(&path);
    assert!(actor.start_git(&[], false)?);
    actor.crdt_doc.update_text("first and a peer's edit", &path);
    actor.write_file(&path);
    assert_eq!(
        std::fs::read_to_string(dir.path().join("shared-file"))?,
        "first and a peer's edit",
        "the write waited for a command that only reads"
    );
    // A command that writes files still defers.
    actor.finish_git()?;
    assert!(actor.start_git(&[], true)?);
    actor.crdt_doc.update_text("changed while Git writes", &path);
    actor.write_file(&path);
    assert_eq!(
        std::fs::read_to_string(dir.path().join("shared-file"))?,
        "first and a peer's edit"
    );
    Ok(())
}

#[tokio::test]
async fn opening_missing_file_during_git_requires_retry_without_creating_it() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let (_uri, _reader) = open_test_editor(&mut actor, &RelativePath::new("file1"));
    assert!(actor.start_git(&[], true)?);
    let path = RelativePath::new("new-file");
    let request = EditorProtocolMessageFromEditor::Open {
        uri: actor
            .absolute_path_for_file_path(&path)
            .to_file_uri()
            .to_string(),
        content: "new content".into(),
        saves_file: false,
        daemon_writes: true,
        session: None,
    };
    let error = actor
        .react_to_message_from_editor(1, &request)
        .expect_err("Git owns disk writes");
    assert!(error.message.contains("retry opening"));
    assert!(!dir.path().join("new-file").exists());
    actor.finish_git()?;
    actor
        .react_to_message_from_editor(1, &request)
        .expect("retry open after Git");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("new-file"))?,
        "new content"
    );
    Ok(())
}

/// The editor's end of its queue, as its writer task uses it.
struct EditorReader {
    id: EditorId,
    asked: Option<oneshot::Receiver<Vec<OutgoingMessage>>>,
    disconnected: bool,
}

fn connect_test_editor(actor: &mut DocumentActor, id: EditorId) -> EditorReader {
    actor.handle_message(DocMessage::NewEditorConnection(id));
    let (response_tx, response) = oneshot::channel();
    actor.handle_message(DocMessage::NextForEditor(id, response_tx));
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
            actor.handle_message(DocMessage::NextForEditor(reader.id, response_tx));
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

fn open_test_editor(
    actor: &mut DocumentActor,
    path: &RelativePath,
) -> (String, EditorReader) {
    let uri = actor
        .absolute_path_for_file_path(path)
        .to_file_uri()
        .to_string();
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
            },
        )
        .expect("open");
    (uri, reader)
}

#[tokio::test]
async fn binary_round_trip_requires_editor_reopen() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("file1");
    let (uri, _reader) = open_test_editor(&mut actor, &path);
    std::fs::write(dir.path().join("file1"), [0xff])?;
    actor.file_created_or_changed(&path);
    std::fs::write(dir.path().join("file1"), b"different text")?;
    actor.file_created_or_changed(&path);
    let edit = TextDelta::from(dissimilar::diff("content1", "Qontent1"));
    assert!(
        actor
            .react_to_message_from_editor(
                1,
                &EditorProtocolMessageFromEditor::Edit {
                    uri: uri.clone(),
                    revision: 0,
                    delta: crate::types::EditorTextDelta::try_from_delta(edit, "content1")?,
                    session: None,
                    n: None,
                }
            )
            .is_err(),
        "stale buffer must not edit replacement text"
    );
    assert!(
        actor
            .react_to_message_from_editor(
                1,
                &EditorProtocolMessageFromEditor::Save { uri: uri.clone() }
            )
            .is_err(),
        "stale buffer must not report a successful save"
    );
    actor.assert_file_content(&path, "different text");
    assert_eq!(std::fs::read(dir.path().join("file1"))?, b"different text");
    actor
        .react_to_message_from_editor(
            1,
            &EditorProtocolMessageFromEditor::Open {
                uri: uri.clone(),
                content: "different text".into(),
                saves_file: false,
                daemon_writes: true,
                session: None,
            },
        )
        .expect("reopen replacement");
    actor
        .react_to_message_from_editor(1, &EditorProtocolMessageFromEditor::Save { uri })
        .expect("save after reopen");
    Ok(())
}

#[tokio::test]
async fn failed_save_returns_error_and_can_be_retried() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("file1");
    let (uri, _reader) = open_test_editor(&mut actor, &path);
    actor.persist = true;
    let _ = actor.persist();
    actor.crdt_doc.update_text("unsaved typing", &path);
    std::fs::remove_dir_all(dir.path().join(".teamtypev"))?;
    std::fs::write(dir.path().join(".teamtypev"), b"occupied")?;
    let save = EditorProtocolMessageFromEditor::Save { uri };
    assert!(actor.react_to_message_from_editor(1, &save).is_err());
    assert!(actor.flush_git_files().is_err());
    actor.assert_file_content(&path, "unsaved typing");
    assert_eq!(std::fs::read(dir.path().join("file1"))?, b"content1");
    std::fs::remove_file(dir.path().join(".teamtypev"))?;
    actor.retry_save()?;
    actor
        .react_to_message_from_editor(1, &save)
        .expect("retry save");
    assert_eq!(std::fs::read(dir.path().join("file1"))?, b"unsaved typing");
    let recovered = Document::load(&std::fs::read(dir.path().join(".teamtypev/doc"))?);
    assert_eq!(
        recovered.current_file_content(&path),
        actor.current_file_content(&path)
    );
    Ok(())
}

#[test]
fn displaced_binary_bytes_are_reconciled() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("file1");
    actor
        .crdt_doc
        .set_file(document::Content::Bytes(vec![0xff, 1]), &path);
    std::fs::write(dir.path().join("file1"), [0xff, 2])?;
    let _ = actor.ensure_file_has_bytes(&path, &[0xff, 1]);
    assert_eq!(
        actor.current_file_content(&path),
        Some(&document::Content::Bytes(vec![0xff, 2]))
    );
    actor.write_file(&path);
    assert_eq!(std::fs::read(dir.path().join("file1"))?, [0xff, 2]);
    Ok(())
}

/// Starts a daemon over `dir` the way a restart after a crash does.
fn restarted_actor(dir: &TempDir) -> DocumentActor {
    let (_doc_message_tx, doc_message_rx) = mpsc::channel(1);
    let (doc_changed_ping_tx, _doc_changed_ping_rx) = broadcast::channel::<()>(1);
    DocumentActor::new(
        doc_message_rx,
        doc_changed_ping_tx,
        AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..Default::default()
        },
        false,
        true,
        true,
    )
}

#[test]
fn crash_after_writing_a_peers_edit_does_not_duplicate_it_on_restart() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    actor.read_current_content_from_dir(true);
    actor.persist()?;
    // A peer's edit arrives and is applied, as in `ReceiveSyncMessage`.
    actor.crdt_doc.update_text("line1\npeer\n", &path);
    actor.mark_pending([path.clone()]);
    // The write reaches the disk (after saving the document), then the daemon is killed before
    // it clears the pending record.
    actor.ensure_file_has_bytes(&path, b"line1\npeer\n")?;
    drop(actor);
    assert!(dir.path().join(".teamtypev/pending-writes").exists());
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "line1\npeer\n");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("shared"))?,
        "line1\npeer\n"
    );
    Ok(())
}

/// A daemon over a persisted, shared file "shared" holding "line1\n", with a peer's edit applied
/// to the document and recorded as pending (the state right after `mark_pending`).
fn actor_with_pending_peer_edit(dir: &TempDir) -> Result<DocumentActor> {
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    let mut actor = DocumentActor::setup_for_testing(dir);
    actor.persist = true;
    actor.read_current_content_from_dir(true);
    actor.persist()?;
    let path = RelativePath::new("shared");
    actor.crdt_doc.update_text("line1\npeer\n", &path);
    actor.mark_pending([path]);
    Ok(actor)
}

#[test]
fn crash_after_saving_the_document_before_writing_finishes_the_write() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    actor.persist()?;
    drop(actor);
    assert_eq!(std::fs::read(dir.path().join("shared"))?, b"line1\n");
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&RelativePath::new("shared"), "line1\npeer\n");
    assert_eq!(
        std::fs::read(dir.path().join("shared"))?,
        b"line1\npeer\n",
        "the interrupted write is finished, not read as an outside edit that reverts the peer"
    );
    Ok(())
}

#[test]
fn crash_before_saving_the_document_keeps_the_old_state() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    drop(actor_with_pending_peer_edit(&dir)?);
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&RelativePath::new("shared"), "line1\n");
    assert_eq!(std::fs::read(dir.path().join("shared"))?, b"line1\n");
    Ok(())
}

#[test]
fn crash_with_git_changes_during_pending_peer_edit_merges_both() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    actor.persist()?;
    drop(actor);
    // Git rewrote the file while the peer's edit was still waiting to be written.
    std::fs::write(dir.path().join("shared"), "git\nline1\n")?;
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&RelativePath::new("shared"), "git\nline1\npeer\n");
    assert_eq!(
        std::fs::read(dir.path().join("shared"))?,
        b"git\nline1\npeer\n"
    );
    Ok(())
}


// A write that fails (here: the directory is read-only for a moment) must not make the next
// directory rescan read the missing file as "deleted on disk" and delete it from the shared
// document for every peer; once the disk is writable again the file must appear.
#[cfg(unix)]
#[tokio::test]
async fn failed_write_of_a_peers_file_does_not_delete_it_on_rescan() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempdir()?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("from_peer");
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o555))?;
    if std::fs::File::create(dir.path().join("probe")).is_ok() {
        return Ok(()); // permissions not enforced (e.g. running as root)
    }
    actor
        .crdt_doc
        .set_file(document::Content::String("peer text".into()), &path);
    actor.write_file(&path);
    assert!(!dir.path().join("from_peer").exists());
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o755))?;
    actor.read_current_content_from_dir(false);
    assert!(
        actor.crdt_doc.file_exists(&path),
        "rescan deleted the peer's file from the shared document"
    );
    actor.handle_message(DocMessage::RescanFiles);
    assert_eq!(std::fs::read_to_string(dir.path().join("from_peer"))?, "peer text");
    Ok(())
}

#[test]
fn torn_incremental_append_does_not_break_restart() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    actor.persist()?;
    actor.crdt_doc.update_text("line1\npeer\nmore\n", &RelativePath::new("shared"));
    // Incremental append, then the machine dies after only part of it reached the disk.
    let doc = dir.path().join(".teamtypev/doc");
    let full = std::fs::read(&doc)?;
    actor.persist()?;
    let whole = std::fs::read(&doc)?;
    assert!(whole.len() > full.len());
    std::fs::write(&doc, &whole[..full.len() + (whole.len() - full.len()) / 2])?;
    drop(actor);
    let restarted = restarted_actor(&dir);
    let content = restarted.current_file_content(&RelativePath::new("shared"));
    assert!(content.is_some(), "recovered document lost the file");
    Ok(())
}

#[test]
fn kill_while_replacing_keeps_an_outside_write_made_since_the_last_read() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    actor.read_current_content_from_dir(true);
    actor.persist()?;
    actor.crdt_doc.update_text("line1\npeer\n", &path);
    actor.mark_pending([path.clone()]);
    actor.persist()?;
    // An outside program writes after the daemon's last read; the daemon swaps its bytes in and is
    // killed before it has merged the displaced ones.
    std::fs::write(dir.path().join("shared"), "outside\nline1\n")?;
    let prefix = displaced_prefix(&path);
    let (displaced, kept) = sandbox::replace_file_keeping(
        &actor.app_config.base_dir,
        &actor.absolute_path_for_file_path(&path),
        b"line1\npeer\n",
        Some(&prefix),
        None,
    )?;
    assert_eq!(displaced.as_deref(), Some(b"outside\nline1\n".as_slice()));
    assert!(kept.is_some());
    drop(actor);
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "outside\nline1\npeer\n");
    assert_eq!(
        std::fs::read(dir.path().join("shared"))?,
        b"outside\nline1\npeer\n"
    );
    let left: Vec<_> = std::fs::read_dir(dir.path().join(".teamtypev"))?
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().starts_with("displaced-"))
        .collect();
    assert!(left.is_empty());
    Ok(())
}

#[test]
fn normal_replacement_leaves_no_displaced_file() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    std::fs::write(dir.path().join("shared"), "outside\nline1\n")?;
    actor.try_write_file(&RelativePath::new("shared"))?;
    actor.assert_file_content(&RelativePath::new("shared"), "outside\nline1\npeer\n");
    let left = std::fs::read_dir(dir.path().join(".teamtypev"))?
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().starts_with("displaced-"))
        .count();
    assert_eq!(left, 0);
    Ok(())
}

// A removal event that arrives while a write of that file is pending (it failed) is not a
// deletion by the user and must not delete the file from the shared document.
#[cfg(unix)]
#[tokio::test]
async fn removal_event_during_a_failed_write_does_not_delete_the_file() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempdir()?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("from_peer");
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o555))?;
    if std::fs::File::create(dir.path().join("probe")).is_ok() {
        return Ok(()); // permissions not enforced (e.g. running as root)
    }
    actor
        .crdt_doc
        .set_file(document::Content::String("peer text".into()), &path);
    actor.write_file(&path);
    actor.handle_watcher_event(&WatcherEvent {
        file_path: dir.path().join("from_peer"),
        event_type: WatcherEventType::Removed,
    });
    assert!(actor.crdt_doc.file_exists(&path));
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o755))?;
    actor.handle_message(DocMessage::RescanFiles);
    assert_eq!(std::fs::read_to_string(dir.path().join("from_peer"))?, "peer text");
    Ok(())
}

// With no further file events, a failed write is still retried by the actor itself.
#[cfg(unix)]
#[tokio::test]
async fn failed_write_is_retried_without_any_event() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempdir()?;
    let (_tx, doc_message_rx) = mpsc::channel(1);
    let (doc_changed_ping_tx, _rx) = broadcast::channel::<()>(1);
    let mut actor = DocumentActor::new(
        doc_message_rx,
        doc_changed_ping_tx,
        AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..Default::default()
        },
        true,
        true,
        false,
    );
    let path = RelativePath::new("from_peer");
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o555))?;
    if std::fs::File::create(dir.path().join("probe")).is_ok() {
        return Ok(());
    }
    actor
        .crdt_doc
        .set_file(document::Content::String("peer text".into()), &path);
    actor.write_file(&path);
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o755))?;
    let file = dir.path().join("from_peer");
    let _ = tokio::time::timeout(Duration::from_secs(5), async {
        // `_tx` stays alive, so `run` only returns when dropped by the timeout.
        let runner = actor.run();
        tokio::pin!(runner);
        tokio::select! {
            () = &mut runner => {}
            () = async { while !file.exists() { sleep(Duration::from_millis(10)).await } } => {}
        }
    })
    .await;
    assert_eq!(std::fs::read_to_string(&file)?, "peer text");
    Ok(())
}

#[test]
fn crash_before_removing_a_file_a_peer_deleted_does_not_resurrect_it() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    actor.crdt_doc.remove_file(&path);
    actor.persist()?;
    drop(actor);
    assert!(dir.path().join("shared").exists());
    let restarted = restarted_actor(&dir);
    assert!(restarted.current_file_content(&path).is_none());
    assert!(!dir.path().join("shared").exists());
    Ok(())
}

#[test]
fn crash_before_creating_a_file_a_peer_created_still_creates_it() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    let created = RelativePath::new("created");
    actor.crdt_doc.update_text("new\n", &created);
    actor.mark_pending([created.clone()]);
    actor.persist()?;
    drop(actor);
    assert!(!dir.path().join("created").exists());
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&created, "new\n");
    assert_eq!(std::fs::read(dir.path().join("created"))?, b"new\n");
    Ok(())
}

#[test]
fn crash_with_an_unsaved_editor_edit_keeps_the_disk_version_once() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    actor.read_current_content_from_dir(true);
    actor.files_open_in_editors.insert(path.clone());
    actor.save_files_open_in_editors();
    actor.crdt_doc.update_text("line1\neditor\n", &path);
    actor.persist()?;
    drop(actor);
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "line1\n");
    assert_eq!(std::fs::read(dir.path().join("shared"))?, b"line1\n");
    Ok(())
}

#[test]
fn crash_after_merging_an_outside_edit_before_writing_keeps_it_once() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    actor.read_current_content_from_dir(true);
    actor.persist()?;
    std::fs::write(dir.path().join("shared"), "line1\nout\n")?;
    actor.file_created_or_changed(&path);
    actor.persist()?;
    drop(actor);
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "line1\nout\n");
    assert_eq!(std::fs::read(dir.path().join("shared"))?, b"line1\nout\n");
    Ok(())
}

#[test]
fn finish_git_writes_every_deferred_edit_and_clears_the_records() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    let path = RelativePath::new("shared");
    assert!(actor.start_git(&[], true)?);
    actor.write_file(&path);
    assert_eq!(std::fs::read(dir.path().join("shared"))?, b"line1\n");
    actor.finish_git()?;
    assert_eq!(std::fs::read(dir.path().join("shared"))?, b"line1\npeer\n");
    assert!(actor.read_pending().is_empty());
    Ok(())
}

#[test]
fn staged_bytes_left_by_a_kill_before_the_swap_are_not_merged_as_an_outside_edit() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    actor.persist()?;
    let staged = dir
        .path()
        .join(".teamtypev")
        .join(format!("{}stage", displaced_prefix(&path)));
    std::fs::write(&staged, "line1\npeer\n")?;
    drop(actor);
    // Another program changed the file meanwhile, so the restart merges before it writes.
    std::fs::write(dir.path().join("shared"), "outside\nline1\n")?;
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "outside\nline1\npeer\n");
    assert!(!staged.exists());
    Ok(())
}

#[test]
fn skipping_a_write_that_is_already_on_disk_still_saves_the_document() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    std::fs::write(dir.path().join("shared"), "line1\npeer\n")?;
    actor.try_write_file(&path)?;
    drop(actor);
    let saved = Document::load(&std::fs::read(dir.path().join(".teamtypev/doc"))?);
    assert_eq!(
        saved.current_file_content(&path),
        Some(&document::Content::String("line1\npeer\n".into()))
    );
    Ok(())
}

fn displaced_files(dir: &TempDir) -> Vec<String> {
    std::fs::read_dir(dir.path().join(".teamtypev"))
        .unwrap()
        .flatten()
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .filter(|name| name.starts_with("displaced-"))
        .collect()
}

#[test]
fn kill_after_saving_a_displaced_merge_does_not_merge_it_again() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    actor.persist()?;
    actor.kill_before_displaced_cleanup = Some(());
    // An outside write lands after the scan and before the swap.
    std::fs::write(dir.path().join("shared"), "outside\nline1\n")?;
    actor.ensure_file_has_bytes(&path, b"line1\npeer\n")?;
    assert_eq!(displaced_files(&dir).len(), 2, "displaced file and its base");
    drop(actor);
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "outside\nline1\npeer\n");
    assert_eq!(displaced_files(&dir), Vec::<String>::new());
    Ok(())
}

#[test]
fn kill_after_a_second_outside_write_merges_against_the_scanned_base() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    // First outside write: scanned and merged before the swap, then saved.
    std::fs::write(dir.path().join("shared"), "X\nline1\n")?;
    actor.file_created_or_changed(&path);
    actor.persist()?;
    // A second outside write lands before the swap; the daemon is killed right after it.
    std::fs::write(dir.path().join("shared"), "X\nline1\nY\n")?;
    let base = actor.disk_content.get(&path).cloned();
    let content = actor.current_file_content(&path).cloned();
    let Some(document::Content::String(content)) = content else {
        panic!("text file")
    };
    let (displaced, kept) = sandbox::replace_file_keeping(
        &actor.app_config.base_dir,
        &actor.absolute_path_for_file_path(&path),
        content.as_bytes(),
        Some(&displaced_prefix(&path)),
        base.as_deref(),
    )?;
    assert_eq!(displaced.as_deref(), Some(b"X\nline1\nY\n".as_slice()));
    assert!(kept.is_some());
    drop(actor);
    let restarted = restarted_actor(&dir);
    let Some(document::Content::String(text)) = restarted.current_file_content(&path) else {
        panic!("text file")
    };
    assert_eq!(text.matches("X\n").count(), 1, "first outside edit applied twice: {text:?}");
    assert!(text.contains("peer\n") && text.contains("Y\n"), "{text:?}");
    assert_eq!(std::fs::read_to_string(dir.path().join("shared"))?, *text);
    Ok(())
}

#[test]
fn kill_after_a_displaced_merge_without_a_prior_record_keeps_the_outside_edit() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    actor.read_current_content_from_dir(true);
    actor.persist()?;
    // The document changed without a pending record (for example from the watcher).
    actor.crdt_doc.update_text("line1\nlocal\n", &path);
    actor.kill_before_displaced_cleanup = None;
    std::fs::write(dir.path().join("shared"), "outside\nline1\n")?;
    actor.ensure_file_has_bytes(&path, b"line1\nlocal\n")?;
    // Killed before the write that follows the merge.
    drop(actor);
    let restarted = restarted_actor(&dir);
    let Some(document::Content::String(text)) = restarted.current_file_content(&path) else {
        panic!("text file")
    };
    assert!(text.contains("outside\n") && text.contains("local\n"), "{text:?}");
    assert_eq!(text.matches("local\n").count(), 1, "{text:?}");
    Ok(())
}

#[test]
fn kill_after_scanning_git_changes_before_the_pending_write_does_not_apply_them_twice() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    let mut actor = actor_with_pending_peer_edit(&dir)?;
    assert!(actor.start_git(&[], true)?);
    // Git rewrites the file while the peer's edit waits; Git finishes and the daemon scans it, then
    // saves the document (at the end of the message) before the deferred write.
    std::fs::write(dir.path().join("shared"), "git\nline1\n")?;
    actor.git_running = false;
    actor.read_current_content_from_dir(false);
    actor.persist()?;
    drop(actor);
    let restarted = restarted_actor(&dir);
    let Some(document::Content::String(text)) = restarted.current_file_content(&path) else {
        panic!("text file")
    };
    assert_eq!(text.matches("git\n").count(), 1, "Git's change applied twice: {text:?}");
    assert!(text.contains("peer\n"), "{text:?}");
    assert_eq!(std::fs::read_to_string(dir.path().join("shared"))?, *text);
    Ok(())
}

// An editor may send `open` for a file it already has open, without `close`. The daemon then
// replaces that file's OT session with a fresh one at revision 0 holding the editor's buffer and
// sends the catch-up edit as for a first open, so later edits apply to the shared text. (Daemon
// edits still in flight from the old session are the reopen hazard of
// `reopened_session_applies_stale_daemon_edit_unless_old_messages_are_drained`.)
// Verus model: daemon_proof (`open` on an owner).
#[tokio::test]
async fn open_of_an_already_open_file_restarts_its_session() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("file1");
    let (uri, _reader) = open_test_editor(&mut actor, &path);
    let edit = |old: &str, new: &str, revision| EditorProtocolMessageFromEditor::Edit {
        uri: uri.clone(),
        revision,
        delta: crate::types::EditorTextDelta::try_from_delta(
            TextDelta::from(dissimilar::diff(old, new)),
            old,
        )
        .unwrap(),
        session: None,
        n: None,
    };
    actor
        .react_to_message_from_editor(1, &edit("content1", "Xcontent1", 0))
        .expect("edit");
    actor.assert_file_content(&path, "Xcontent1");
    // Open again with a stale buffer: the new session starts at that buffer and revision 0.
    actor
        .react_to_message_from_editor(
            1,
            &EditorProtocolMessageFromEditor::Open {
                uri: uri.clone(),
                content: "content1".into(),
                saves_file: false,
                daemon_writes: true,
                session: None,
            },
        )
        .expect("second open");
    actor.assert_file_content(&path, "Xcontent1");
    // An edit made before the editor received the catch-up edit is transformed against it.
    actor
        .react_to_message_from_editor(1, &edit("content1", "content1Y", 0))
        .expect("edit in the new session");
    actor.assert_file_content(&path, "Xcontent1Y");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("file1"))?,
        "Xcontent1Y"
    );
    Ok(())
}

#[test]
fn kill_while_recovering_a_displaced_edit_after_its_save_keeps_it() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    actor.read_current_content_from_dir(true);
    actor.crdt_doc.update_text("line1\nlocal\n", &path);
    actor.persist()?;
    drop(actor);
    // Left by a kill right after a swap: our bytes on disk, no pending record, the outside
    // version and the base the daemon had read kept in `.teamtypev`.
    std::fs::write(dir.path().join("shared"), "line1\nlocal\n")?;
    let kept = dir
        .path()
        .join(".teamtypev")
        .join(format!("{}abc", displaced_prefix(&path)));
    std::fs::write(&kept, "outside\nline1\n")?;
    let mut base = kept.into_os_string();
    base.push(".base");
    std::fs::write(base, "line1\n")?;
    // Recovery merges and saves, then is killed before its write.
    KILL_BEFORE_SWAP.with(|kill| kill.set(true));
    let first = restarted_actor(&dir);
    KILL_BEFORE_SWAP.with(|kill| kill.set(false));
    drop(first);
    let restarted = restarted_actor(&dir);
    let Some(document::Content::String(text)) = restarted.current_file_content(&path) else {
        panic!("text file")
    };
    assert_eq!(text, "outside\nline1\nlocal\n");
    let text = text.clone();
    assert_eq!(std::fs::read_to_string(dir.path().join("shared"))?, text);
    assert_eq!(displaced_files(&dir), Vec::<String>::new());
    Ok(())
}

#[test]
fn records_left_without_a_document_are_void() -> Result<()> {
    // A run died after recording a write and before it ever saved the document.
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "line1\n")?;
    std::fs::create_dir_all(dir.path().join(".teamtypev"))?;
    let stale: Vec<(String, Option<Vec<u8>>)> = vec![("shared".into(), Some(b"old\n".to_vec()))];
    std::fs::write(
        dir.path().join(".teamtypev/pending-writes"),
        postcard::to_allocvec(&stale)?,
    )?;
    // The next run has no document to load the records for; it takes the files as they are.
    let mut actor = restarted_actor(&dir);
    actor.persist()?;
    drop(actor);
    std::fs::write(dir.path().join("shared"), "line1\nuser\n")?;
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "line1\nuser\n");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("shared"))?,
        "line1\nuser\n",
        "the void record's base must not be merged against"
    );
    Ok(())
}

#[test]
fn records_left_beside_an_unreadable_document_are_void() -> Result<()> {
    // The saved document is damaged and set aside; the records were made for it, not for the
    // empty one that replaces it.
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("shared");
    std::fs::write(dir.path().join("shared"), "old\n")?;
    std::fs::create_dir_all(dir.path().join(".teamtypev"))?;
    std::fs::write(dir.path().join(".teamtypev/doc"), b"not an automerge document")?;
    let stale: Vec<(String, Option<Vec<u8>>)> = vec![("shared".into(), Some(b"old\n".to_vec()))];
    std::fs::write(
        dir.path().join(".teamtypev/pending-writes"),
        postcard::to_allocvec(&stale)?,
    )?;
    let mut actor = restarted_actor(&dir);
    actor.persist()?;
    assert!(dir.path().join(".teamtypev/doc.corrupt").exists());
    assert!(actor.pending.borrow().list().is_empty());
    actor.assert_file_content(&path, "old\n");
    drop(actor);
    assert_eq!(
        std::fs::read_to_string(dir.path().join("shared"))?,
        "old\n"
    );
    let restarted = restarted_actor(&dir);
    restarted.assert_file_content(&path, "old\n");
    Ok(())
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

fn request(actor: &mut DocumentActor, editor_id: EditorId, id: usize, payload: EditorProtocolMessageFromEditor) {
    let id = JSONRPCId::Usize(id);
    actor.handle_message(DocMessage::FromEditor(editor_id, IncomingMessage::Request { id, payload }));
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
    let saved = std::fs::read(dir.path().join(".teamtypev/doc")).expect("a saved document");
    Document::load(&saved).current_file_content(path).cloned()
}

/// While the document cannot be saved, an edit is not answered, nor does a later message confirm
/// it silently (an editor takes a daemon's edit for the confirmation of its own); only the user's
/// own save is refused at once. When saving works again, everything arrives in its order.
#[tokio::test]
async fn an_edit_is_answered_once_it_is_saved() {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    let path = RelativePath::new("file1");
    let (uri, mut reader) = open_test_editor(&mut actor, &path);
    actor.persist_successes_left = Some(0);
    request(&mut actor, 1, 7, insert_at_start(&uri, 0, "typed "));
    std::fs::write(dir.path().join("file1"), "content1 outside").expect("outside write");
    actor.handle_message(DocMessage::RescanFiles);
    assert_eq!(received(&mut actor, &mut reader), vec![]);
    let save = EditorProtocolMessageFromEditor::Save { uri };
    request(&mut actor, 1, 8, save);
    let refused = received(&mut actor, &mut reader);
    assert_eq!(refused.iter().map(answered).collect::<Vec<_>>(), [Some((8, false))]);

    actor.persist_successes_left = None;
    // As the retry timer does.
    actor.handle_message(DocMessage::RescanFiles);
    let messages = received(&mut actor, &mut reader);
    assert_eq!(answered(&messages[0]), Some((7, true)), "{messages:?}");
    assert!(
        matches!(
            &messages[1..],
            [OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit { revision: 1, .. })]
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
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    let path = RelativePath::new("file1");
    let (uri, mut other) = open_test_editor(&mut actor, &path);
    let mut stopped = connect_test_editor(&mut actor, 2);
    let open = EditorProtocolMessageFromEditor::Open {
        uri: uri.clone(),
        content: "content1".into(),
        saves_file: false,
        daemon_writes: true,
        session: None,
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
    let answers: Vec<_> = received(&mut actor, &mut stopped).iter().filter_map(answered).collect();
    assert_eq!(answers, (0..=n_applied).map(|n| (n, true)).collect::<Vec<_>>());
    assert!(stopped.disconnected);
    actor.assert_file_content(&path, &format!("{}content1", "x".repeat(n_applied)));
    request(&mut actor, 1, 1, insert_at_start(&uri, n_applied, "y"));
    assert!(received(&mut actor, &mut other).iter().any(|message| answered(message) == Some((1, true))));
}

/// A peer is given the newest cursor of each person, and only once the text it stands in is saved
/// and on the way.
#[tokio::test]
async fn a_cursor_waits_until_its_text_could_be_saved() {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    let path = RelativePath::new("file1");
    let (outbox, alive) = PeerOutbox::new();
    actor.handle_message(DocMessage::NewPeer(1, outbox));
    let mut peer = Document::default();
    let (mut state, mut peer_state) = (SyncState::new(), SyncState::new());
    let mut ask = |actor: &mut DocumentActor| {
        let (response_tx, mut response) = oneshot::channel();
        actor.handle_message(DocMessage::GenerateSyncMessage {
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
            actor.handle_message(DocMessage::ReceiveSyncMessage {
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
    actor.persist_successes_left = Some(0);
    actor.crdt_doc.update_text("content1 and more", &path);
    for sequence_number in 1..=3 {
        actor.handle_message(DocMessage::ReceiveEphemeral(EphemeralMessage {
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
    actor.persist_successes_left = None;
    while ping.try_recv() != Err(broadcast::error::TryRecvError::Empty) {}
    actor.retry_save().expect("saving works again");
    assert_ne!(ping.try_recv(), Err(broadcast::error::TryRecvError::Empty), "nobody asks for the text once it is saved");
    assert_eq!(ask(&mut actor), (true, vec![3]));
    assert_eq!(ask(&mut actor).1, Vec::<usize>::new());
    drop(alive);
    actor.handle_message(DocMessage::RescanFiles);
    assert!(actor.peers.is_empty(), "the peer is gone");
}

/// However often an editor that does not read gets the same person's cursor, only the newest waits.
#[tokio::test]
async fn cursors_do_not_pile_up_for_an_editor_that_does_not_read() {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.app_config.max_waiting_bytes = Some(1000);
    let mut stopped = connect_test_editor(&mut actor, 1);
    for sequence_number in 1..=1000 {
        actor.handle_message(DocMessage::ReceiveEphemeral(EphemeralMessage {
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
            OutgoingMessage::Notification(EditorProtocolMessageToEditor::Cursor { name, .. }) => name.as_deref(),
            _ => panic!("{waiting:?}"),
        })
        .collect();
    // The writer had taken the first one.
    assert_eq!(names, [Some("1"), Some("1000")]);
}

/// While saving fails, the whole document is written anew only by the retries, not by every message.
#[tokio::test]
async fn a_failed_save_is_not_tried_again_for_every_message() {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    let (uri, _reader) = open_test_editor(&mut actor, &RelativePath::new("file1"));
    std::fs::remove_dir_all(dir.path().join(".teamtypev")).expect("removed");
    std::fs::write(dir.path().join(".teamtypev"), b"occupied").expect("occupied");
    request(&mut actor, 1, 1, insert_at_start(&uri, 0, "x"));
    assert!(actor.last_save == LastSave::Failed);
    std::fs::remove_file(dir.path().join(".teamtypev")).expect("free again");
    request(&mut actor, 1, 2, insert_at_start(&uri, 0, "x"));
    assert!(!dir.path().join(".teamtypev/doc").exists());
    actor.handle_message(DocMessage::RescanFiles);
    assert!(dir.path().join(".teamtypev/doc").exists());
}

/// An editor that ends its side of the connection right after an edit, as `agent-edit` could, still
/// gets the answer; one that cannot be written to is forgotten.
#[tokio::test]
async fn an_editor_that_sends_no_more_still_gets_its_answers() {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    for id in [1, 2] {
        let mut reader = connect_test_editor(&mut actor, id);
        for n in 0..3 {
            request(&mut actor, id, n, EditorProtocolMessageFromEditor::DaemonWriter { named_edits: false });
        }
        actor.handle_message(DocMessage::CloseEditorConnection(id));
        if id == 1 {
            let answers: Vec<_> = received(&mut actor, &mut reader).iter().filter_map(answered).collect();
            assert_eq!(answers, [(0, true), (1, true), (2, true)]);
        } else {
            assert_eq!(actor.editor_outboxes.len(), 1);
            actor.handle_message(DocMessage::LostEditor(id));
        }
        assert!(actor.editor_outboxes.is_empty());
    }
}

/// An editor whose client died learns which of its edits the document has, once they are saved, and
/// what the dead client still had on the way changes nothing after that.
#[tokio::test]
async fn an_editor_learns_which_edits_arrived_before_its_client_died() {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    actor.persist = true;
    let path = RelativePath::new("file1");
    let uri = actor.absolute_path_for_file_path(&path).to_file_uri().to_string();
    let open = |session: &str| EditorProtocolMessageFromEditor::Open {
        uri: uri.clone(),
        content: "content1".into(),
        saves_file: false,
        daemon_writes: true,
        session: Some(session.into()),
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
    };
    let results = |messages: &[OutgoingMessage]| -> Vec<serde_json::Value> {
        messages
            .iter()
            .filter_map(|message| match message {
                OutgoingMessage::Response(JSONRPCResponse::RequestSuccess { result, .. }) => Some(result.clone()),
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
    request(&mut actor, 2, 1, EditorProtocolMessageFromEditor::DaemonWriter { named_edits: true });
    assert_eq!(results(&received(&mut actor, &mut alive)), [serde_json::json!({"namedEdits": 1})]);
    request(&mut actor, 1, 1, open("s"));
    request(&mut actor, 1, 2, edit(1, "a"));
    actor.persist_successes_left = Some(0);
    request(&mut actor, 1, 3, edit(2, "b"));
    request(&mut actor, 2, 2, applied("s"));
    assert!(received(&mut actor, &mut alive).is_empty(), "edit 2 is not saved yet");
    actor.persist_successes_left = None;
    actor.retry_save().expect("saving works again");
    actor.handle_message(DocMessage::RescanFiles);
    assert_eq!(results(&received(&mut actor, &mut alive)), [serde_json::json!({"n": 2})]);

    request(&mut actor, 1, 4, edit(3, "c"));
    request(&mut actor, 2, 3, applied("unread"));
    assert_eq!(results(&received(&mut actor, &mut alive)), [serde_json::json!({"n": null})]);
    request(&mut actor, 1, 5, open("unread"));
    assert_eq!(text(&actor), "bacontent1");
    assert!(!actor.editor_connections[&1].owns(&path));
}

/// Of the edits of one session, one that comes twice or too early is refused and changes nothing.
#[tokio::test]
async fn a_named_edit_out_of_turn_changes_nothing() {
    for bad_n in [1, 3] {
        let dir = setup_filesystem_for_testing();
        let mut actor = DocumentActor::setup_for_testing(&dir);
        let path = RelativePath::new("file1");
        let uri = actor.absolute_path_for_file_path(&path).to_file_uri().to_string();
        let mut reader = connect_test_editor(&mut actor, 1);
        request(&mut actor, 1, 0, EditorProtocolMessageFromEditor::Open {
            uri: uri.clone(),
            content: "content1".into(),
            saves_file: false,
            daemon_writes: true,
            session: Some("s".into()),
        });
        for (id, edit_n) in [(1, 1), (2, bad_n)] {
            request(&mut actor, 1, id, EditorProtocolMessageFromEditor::Edit {
                uri: uri.clone(),
                revision: 0,
                delta: crate::types::factories::ed_delta_single((0, 0), (0, 0), "x"),
                session: Some("s".into()),
                n: Some(edit_n),
            });
        }
        let answers: Vec<_> = received(&mut actor, &mut reader).iter().filter_map(answered).collect();
        assert_eq!(answers, [(0, true), (1, true), (2, false)]);
        assert_eq!(actor.current_file_content(&path), Some(&document::Content::String("xcontent1".into())));
    }
}
