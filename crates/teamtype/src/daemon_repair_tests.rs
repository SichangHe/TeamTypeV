// SPDX-FileCopyrightText: 2026 Sichang He
// SPDX-License-Identifier: AGPL-3.0-or-later

// Files of `.teamtypev` that were deleted while the daemon ran: what the actor saves, and in
// which order.

/// The paths in the saved record of pending writes.
fn recorded_pending_paths(dir: &TempDir) -> Option<Vec<String>> {
    let bytes = std::fs::read(dir.path().join(".teamtypev/pending-writes")).ok()?;
    let entries: Vec<(String, Option<Vec<u8>>)> = postcard::from_bytes(&bytes).ok()?;
    Some(entries.into_iter().map(|(path, _)| path).collect())
}

/// An actor that saved its document and has a record of a pending write.
fn actor_with_pending_write(dir: &TempDir) -> DocumentActor {
    let mut actor = restart(dir);
    let path = RelativePath::new("file1");
    actor.read_current_content_from_dir(false);
    actor.crdt_doc.update_text("content1 changed by a peer", &path);
    actor.mark_pending([path]);
    actor.persist().expect("saves");
    assert_eq!(recorded_pending_paths(dir), Some(vec!["file1".to_owned()]));
    actor
}

fn saved_document_equals_memory(actor: &mut DocumentActor, dir: &TempDir) {
    let bytes = std::fs::read(dir.path().join(".teamtypev/doc")).expect("the saved document");
    let mut saved = Document::try_load(&bytes).expect("loads");
    assert_eq!(saved.save(), actor.crdt_doc.save());
}

/// The directory is gone. The first save fails (the append finds no file), the second saves the
/// whole document. The record of pending writes, which only the actor's memory still has, must be
/// on disk before that second save: a crash right after it would otherwise restart with a
/// document that is ahead of the files and no record of it.
#[test]
fn the_pending_record_is_written_again_before_the_document_after_a_loss() {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_write(&dir);
    std::fs::remove_dir_all(dir.path().join(".teamtypev")).expect("remove");
    // A change to save: with none, the save has nothing to append and does not fail.
    actor.crdt_doc.update_text("another change", &RelativePath::new("file2"));
    assert!(actor.persist().is_err());
    assert!(actor.retry_save().is_ok());
    assert_eq!(recorded_pending_paths(&dir), Some(vec!["file1".to_owned()]));
    saved_document_equals_memory(&mut actor, &dir);
}

/// Killed at any point of that save, a document on disk comes with the record: the order is the
/// record first, then the document.
#[test]
fn a_crash_during_the_save_after_a_loss_never_leaves_the_document_without_the_record() {
    let mut crashes = 0;
    for after in 0..12 {
        let dir = setup_filesystem_for_testing();
        let mut actor = actor_with_pending_write(&dir);
        std::fs::remove_dir_all(dir.path().join(".teamtypev")).expect("remove");
        actor.crdt_doc.update_text("another change", &RelativePath::new("file2"));
        assert!(actor.persist().is_err());
        sandbox::fault::arm(dir.path(), after, true);
        let _ = actor.retry_save();
        crashes += usize::from(sandbox::fault::disarm());
        if dir.path().join(".teamtypev/doc").exists() {
            assert_eq!(
                recorded_pending_paths(&dir),
                Some(vec!["file1".to_owned()]),
                "crashed after {after} changes"
            );
        }
    }
    assert!(crashes >= 2, "the crash went off {crashes} times");
}

/// Only `doc` is gone: the save that fails is followed by a whole one.
#[test]
fn a_lost_document_is_saved_whole_by_the_next_save() {
    let dir = setup_filesystem_for_testing();
    let mut actor = actor_with_pending_write(&dir);
    actor.crdt_doc.update_text("another change", &RelativePath::new("file2"));
    std::fs::remove_file(dir.path().join(".teamtypev/doc")).expect("remove");
    assert!(actor.persist().is_err());
    assert!(actor.retry_save().is_ok());
    saved_document_equals_memory(&mut actor, &dir);
    assert_eq!(recorded_pending_paths(&dir), Some(vec!["file1".to_owned()]));
}

/// The marker id does not change when its file is deleted: the daemon read it once.
#[test]
fn the_marker_owner_is_read_at_the_start() {
    let dir = setup_filesystem_for_testing();
    let actor = restart(&dir);
    let owner = std::fs::read_to_string(dir.path().join(".teamtypev/marker-id"))
        .expect("marker id")
        .lines()
        .next()
        .expect("id")
        .to_owned();
    std::fs::remove_file(dir.path().join(".teamtypev/marker-id")).expect("remove");
    let marker = actor.base_marker(&RelativePath::new("file1"));
    assert!(marker.display().to_string().contains(&owner));
    assert!(!dir.path().join(".teamtypev/marker-id").exists());
}

/// A write that stopped because the document could not be saved says so, instead of blaming
/// the file.
#[test]
fn a_failed_save_before_a_write_is_not_blamed_on_the_file() {
    let dir = setup_filesystem_for_testing();
    let mut actor = restart(&dir);
    actor.persist_successes_left = Some(0);
    let error = actor
        .ensure_file_has_bytes(&RelativePath::new("file1"), b"new bytes")
        .expect_err("the save fails");
    assert!(error.is::<DocumentNotSaved>(), "{error:#}");
    let text = format!("{error:#}");
    assert!(text.contains("the shared document could not be saved first"), "{text}");
    assert!(!text.contains("Failed to write"), "{text}");
}

/// A saved marker id that cannot be read (not a missing one) is left alone: the changes in the
/// saved document carry it, and the next start must be the same author.
#[test]
fn an_unreadable_marker_id_is_not_replaced() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempdir().expect("a directory");
    let marker = dir.path().join(".teamtypev/marker-id");
    std::fs::create_dir_all(marker.parent().expect("a parent")).expect("created");
    let saved = load_marker_owner(dir.path());
    let may = |mode| {
        std::fs::set_permissions(&marker, std::fs::Permissions::from_mode(mode)).expect("set");
    };
    may(0o200); // can be written, not read
    assert_ne!(load_marker_owner(dir.path()), saved);
    may(0o600);
    assert_eq!(load_marker_owner(dir.path()), saved);
}

/// The daemon dies after it wrote a file and before it cleared the record of that write. Another
/// program then changes the file. The restart must not add what the write brought once more.
#[test]
fn an_outside_change_after_an_unrecorded_write_does_not_repeat_the_write() {
    for (written, on_disk, expected) in [
        // Written, then changed from outside.
        (true, "content1\npeer\noutside\n", "content1\npeer\noutside\n"),
        (true, "peer\noutside\n", "peer\noutside\n"),
        // Not written: the outside change is one of the old file.
        (false, "content1\noutside\n", "content1\npeer\noutside\n"),
        (false, "outside\n", "peer\noutside\n"),
    ] {
        let dir = setup_filesystem_for_testing();
        let path = RelativePath::new("file1");
        let file = dir.path().join("file1");
        std::fs::write(&file, "content1\n").expect("written");
        let mut actor = restart(&dir);
        actor.read_current_content_from_dir(false);
        actor.crdt_doc.update_text("content1\npeer\n", &path);
        actor.mark_pending([path.clone()]);
        actor.persist().expect("saves");
        drop(actor);
        std::fs::write(&file, on_disk).expect("written");
        let actor = restart(&dir);
        let shared = actor.current_file_content(&path);
        let Some(document::Content::String(shared)) = shared else {
            panic!("no text");
        };
        let mut lines: Vec<&str> = shared.lines().collect();
        lines.sort_unstable();
        let mut expected: Vec<&str> = expected.lines().collect();
        expected.sort_unstable();
        assert_eq!(lines, expected, "written: {written}, on disk: {on_disk:?}");
        assert_eq!(std::fs::read_to_string(&file).expect("read"), *shared);
    }
}

/// The user deletes lines while the daemon is down, after it died before writing a peer's deletion.
#[test]
fn an_outside_deletion_does_not_bring_back_what_a_peer_deleted() {
    let dir = setup_filesystem_for_testing();
    let path = RelativePath::new("file1");
    let file = dir.path().join("file1");
    std::fs::write(&file, "a\nbbbbbb\ncccccc\nd\n").expect("written");
    let mut actor = restart(&dir);
    actor.read_current_content_from_dir(false);
    actor.crdt_doc.update_text("a\n", &path);
    actor.mark_pending([path.clone()]);
    actor.persist().expect("saves");
    drop(actor);
    std::fs::write(&file, "a\nd\n").expect("written");
    let _actor = restart(&dir);
    assert_eq!(std::fs::read_to_string(&file).expect("read"), "a\n");
}
