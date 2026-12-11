// SPDX-License-Identifier: AGPL-3.0-or-later

#[test]
fn git_completion_preserves_files_created_in_shared_history() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("new-peer-file");
    assert!(actor.start_git(&[])?);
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

#[tokio::test]
async fn opening_missing_file_during_git_requires_retry_without_creating_it() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let (_uri, _reader) = open_test_editor(&mut actor, &RelativePath::new("file1")).await;
    assert!(actor.start_git(&[])?);
    let path = RelativePath::new("new-file");
    let request = EditorProtocolMessageFromEditor::Open {
        uri: actor
            .absolute_path_for_file_path(&path)
            .to_file_uri()
            .to_string(),
        content: "new content".into(),
        saves_file: false,
        daemon_writes: true,
    };
    let error = actor
        .react_to_message_from_editor(1, &request)
        .await
        .expect_err("Git owns disk writes");
    assert!(error.message.contains("retry opening"));
    assert!(!dir.path().join("new-file").exists());
    actor.finish_git()?;
    actor
        .react_to_message_from_editor(1, &request)
        .await
        .expect("retry open after Git");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("new-file"))?,
        "new content"
    );
    Ok(())
}

async fn open_test_editor(
    actor: &mut DocumentActor,
    path: &RelativePath,
) -> (String, tokio::net::UnixStream) {
    let uri = actor
        .absolute_path_for_file_path(path)
        .to_file_uri()
        .to_string();
    let (stream, reader) = tokio::net::UnixStream::pair().expect("editor socket");
    let (_, writer) = tokio::io::split(stream);
    actor.editor_connections.insert(
        1,
        (
            EditorConnection::new("test".into(), actor.app_config.clone()),
            tokio_util::codec::FramedWrite::new(writer, editor::OutgoingProtocolCodec),
        ),
    );
    actor
        .react_to_message_from_editor(
            1,
            &EditorProtocolMessageFromEditor::Open {
                uri: uri.clone(),
                content: "content1".into(),
                saves_file: false,
                daemon_writes: true,
            },
        )
        .await
        .expect("open");
    (uri, reader)
}

#[tokio::test]
async fn binary_round_trip_requires_editor_reopen() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("file1");
    let (uri, _reader) = open_test_editor(&mut actor, &path).await;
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
                }
            )
            .await
            .is_err(),
        "stale buffer must not edit replacement text"
    );
    assert!(
        actor
            .react_to_message_from_editor(
                1,
                &EditorProtocolMessageFromEditor::Save { uri: uri.clone() }
            )
            .await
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
            },
        )
        .await
        .expect("reopen replacement");
    actor
        .react_to_message_from_editor(1, &EditorProtocolMessageFromEditor::Save { uri })
        .await
        .expect("save after reopen");
    Ok(())
}

#[tokio::test]
async fn failed_save_returns_error_and_can_be_retried() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let path = RelativePath::new("file1");
    let (uri, _reader) = open_test_editor(&mut actor, &path).await;
    actor.persist = true;
    let _ = actor.persist();
    actor.crdt_doc.update_text("unsaved typing", &path);
    std::fs::remove_dir_all(dir.path().join(".teamtypev"))?;
    std::fs::write(dir.path().join(".teamtypev"), b"occupied")?;
    let save = EditorProtocolMessageFromEditor::Save { uri };
    assert!(actor.react_to_message_from_editor(1, &save).await.is_err());
    assert!(actor.flush_git_files().is_err());
    actor.assert_file_content(&path, "unsaved typing");
    assert_eq!(std::fs::read(dir.path().join("file1"))?, b"content1");
    std::fs::remove_file(dir.path().join(".teamtypev"))?;
    actor
        .react_to_message_from_editor(1, &save)
        .await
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

#[tokio::test]
async fn editor_file_operations_skip_the_disk_watcher_and_respect_ignores() -> Result<()> {
    let dir = setup_filesystem_for_testing();
    std::fs::write(dir.path().join(".gitignore"), "secret/\n")?;
    let mut actor = DocumentActor::setup_for_testing(&dir);
    let base = actor.app_config.base_dir.clone();
    let uri = move |name: &str| {
        AbsolutePath::from_parts(&base, &RelativePath::new(name))
            .expect("absolute")
            .to_file_uri()
            .to_string()
    };
    let mut ask = async |actor: &mut DocumentActor, message| {
        actor.react_to_message_from_editor(1, &message).await
    };
    let (_, _reader) = open_test_editor(&mut actor, &RelativePath::new("file1")).await;
    let write = |name: &str, content: &str, base64: bool| EditorProtocolMessageFromEditor::WriteFile {
        uri: uri(name),
        content: content.into(),
        base64,
    };

    ask(&mut actor, write("new/a.md", "hello", false)).await.expect("create");
    actor.assert_file_content(&RelativePath::new("new/a.md"), "hello");
    assert_eq!(std::fs::read_to_string(dir.path().join("new/a.md"))?, "hello");
    ask(&mut actor, write("new/a.md", "hello world", false)).await.expect("replace");
    actor.assert_file_content(&RelativePath::new("new/a.md"), "hello world");

    ask(&mut actor, write("new/b.bin", "/wA=", true)).await.expect("binary");
    assert_eq!(std::fs::read(dir.path().join("new/b.bin"))?, [0xff, 0x00]);

    let rename = EditorProtocolMessageFromEditor::RenameFile {
        from: uri("new/a.md"),
        to: uri("moved.md"),
    };
    ask(&mut actor, rename).await.expect("rename");
    actor.assert_file_content(&RelativePath::new("moved.md"), "hello world");
    assert!(actor.current_file_content(&RelativePath::new("new/a.md")).is_none());
    assert!(!dir.path().join("new/a.md").exists());
    let onto_existing = EditorProtocolMessageFromEditor::RenameFile {
        from: uri("moved.md"),
        to: uri("file2"),
    };
    assert!(ask(&mut actor, onto_existing).await.is_err());

    ask(&mut actor, EditorProtocolMessageFromEditor::DeleteFile { uri: uri("moved.md") })
        .await
        .expect("delete");
    assert!(actor.current_file_content(&RelativePath::new("moved.md")).is_none());
    assert!(!dir.path().join("moved.md").exists());

    let open_file = write("file1", "x", false);
    assert!(ask(&mut actor, open_file).await.is_err(), "open files take edits instead");
    let error = ask(&mut actor, write("secret/s.md", "x", false)).await.expect_err("ignored");
    assert_eq!(error.code, crate::editor_protocol::IGNORED_ERROR_CODE);
    assert!(!dir.path().join("secret/s.md").exists());
    assert!(actor.current_file_content(&RelativePath::new("secret/s.md")).is_none());
    Ok(())
}
