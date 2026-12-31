// SPDX-License-Identifier: AGPL-3.0-or-later

#![cfg(feature = "cli")]
#![expect(clippy::disallowed_methods, reason = "a test starts programs itself")]

use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::{
    io::{BufRead, BufReader, Read, Write},
    os::unix::fs::PermissionsExt,
    os::unix::net::UnixListener,
    time::{Duration, Instant},
};

fn spawn_editor_listener(socket: &Path, document: teamtypev::daemon::DocumentActorHandle) {
    static SOCKET_SETUP: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _guard = SOCKET_SETUP.lock().expect("socket setup lock");
    teamtypev::editor::spawn_socket_listener(socket, document).expect("editor listener");
}

fn agent(directory: &Path, args: &[&str]) -> Output {
    std::fs::create_dir_all(directory.join(".teamtypev")).expect("project metadata directory");
    let mut child = Command::new("sh")
        .args(["-c", "umask 022; exec \"$@\"", "teamtypev-test"])
        .arg(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(directory)
        .args(args)
        // Not this process's: `spawn_editor_listener` changes that for a moment, to a directory
        // of another test that may be deleted while the command runs.
        .current_dir(directory)
        .env_remove("TEAMTYPEV_AGENT")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run agent command");
    let mut stdout = child.stdout.take().expect("stdout");
    let mut stderr = child.stderr.take().expect("stderr");
    let stdout = std::thread::spawn(move || {
        let mut bytes = vec![];
        stdout.read_to_end(&mut bytes).expect("read stdout");
        bytes
    });
    let stderr = std::thread::spawn(move || {
        let mut bytes = vec![];
        stderr.read_to_end(&mut bytes).expect("read stderr");
        bytes
    });
    let deadline = Instant::now() + Duration::from_secs(5);
    while child.try_wait().expect("agent status").is_none() {
        if Instant::now() >= deadline {
            child.kill().expect("stop timed-out agent");
            let output = child.wait_with_output().expect("reap timed-out agent");
            panic!("agent command timed out: {args:?}: {output:?}");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    Output {
        status: child.wait().expect("agent exit"),
        stdout: stdout.join().expect("stdout reader"),
        stderr: stderr.join().expect("stderr reader"),
    }
}

fn successful(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("UTF-8 output")
}

#[test]
fn overlapping_edits_are_rejected() {
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    std::fs::write(dir.path().join("note.txt"), "aaa").expect("source");
    let output = agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "aa",
            "--new",
            "X",
        ],
    );
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("occurs 2 times"));
    assert_eq!(
        std::fs::read_to_string(dir.path().join("note.txt")).expect("source"),
        "aaa"
    );
}

#[test]
fn unsafe_snapshot_arguments_are_rejected() {
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    std::fs::write(dir.path().join("note.txt"), "aaa").expect("source");
    std::fs::write(dir.path().join("config"), "project\n").expect("project config");
    std::fs::write(dir.path().join(".teamtypev/config"), "username=keep\n").expect("config");
    for args in [
        vec!["agent-read", "--agent", "..", "--file", "config"],
        vec!["agent-read", "--file", "../config"],
        vec!["agent-diff", "--agent", "../other"],
        vec![
            "agent-edit",
            "--agent",
            "..",
            "--file",
            "note.txt",
            "--old",
            "aaa",
            "--new",
            "changed",
        ],
    ] {
        assert!(!agent(dir.path(), &args).status.success(), "{args:?}");
    }
    assert_eq!(
        std::fs::read_to_string(dir.path().join(".teamtypev/config")).expect("config"),
        "username=keep\n"
    );
    assert_eq!(
        std::fs::read_to_string(dir.path().join("note.txt")).expect("source"),
        "aaa"
    );
}

#[test]
fn snapshots_survive_file_directory_changes_and_long_paths() {
    let dir = tempfile::tempdir().expect("project");
    let a = dir.path().join("a");
    std::fs::write(&a, "parent\n").expect("parent file");
    successful(agent(dir.path(), &["agent-read", "--file", "a"]));
    std::fs::remove_file(&a).expect("remove parent");
    std::fs::create_dir(&a).expect("parent directory");
    std::fs::write(a.join("b"), "child\n").expect("child");
    successful(agent(dir.path(), &["agent-read", "--file", "a/b"]));
    std::fs::remove_dir_all(&a).expect("remove child layout");
    std::fs::write(&a, "new parent\n").expect("parent again");
    successful(agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "a",
            "--old",
            "new parent",
            "--new",
            "new parent",
        ],
    ));
    let file = format!("{}/note.txt", vec!["x".repeat(120); 7].join("/"));
    let path = dir.path().join(&file);
    std::fs::create_dir_all(path.parent().expect("parent")).expect("long directories");
    std::fs::write(&path, "long before\n").expect("long file");
    successful(agent(dir.path(), &["agent-read", "--file", &file]));
    std::fs::write(&path, "long after\n").expect("long change");
    assert!(
        successful(agent(dir.path(), &["agent-diff", "--file", &file]))
            .contains("-long before\n+long after\n")
    );
    assert!(successful(agent(dir.path(), &["agent-diff"])).contains(&file));
}

#[test]
fn standalone_snapshots_are_private_even_with_public_metadata_directory() {
    fn check(path: &Path) {
        for entry in std::fs::read_dir(path).expect("snapshot directory") {
            let path = entry.expect("entry").path();
            let metadata = path.metadata().expect("mode");
            assert_eq!(
                metadata.permissions().mode() & 0o077,
                0,
                "{}",
                path.display()
            );
            if metadata.is_dir() {
                check(&path);
            }
        }
    }
    let dir = tempfile::tempdir().expect("project");
    let metadata = dir.path().join(".teamtypev");
    std::fs::create_dir(&metadata).expect("metadata");
    std::fs::set_permissions(&metadata, std::fs::Permissions::from_mode(0o755))
        .expect("public metadata");
    let source = dir.path().join("secret.txt");
    std::fs::write(&source, "secret\n").expect("source");
    std::fs::set_permissions(&source, std::fs::Permissions::from_mode(0o600))
        .expect("private source");
    successful(agent(dir.path(), &["agent-read", "--file", "secret.txt"]));
    check(&metadata);
}

#[test]
fn blocked_read_snapshots_only_the_bytes_printed() {
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    let file = dir.path().join("note.txt");
    let original = "original".repeat(100_000) + "\n";
    std::fs::write(&file, &original).expect("large source");
    let mut child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(dir.path())
        .current_dir(dir.path())
        .args(["agent-read", "--file", "note.txt"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("agent read");
    let mut stdout = child.stdout.take().expect("stdout");
    let mut first = [0];
    stdout.read_exact(&mut first).expect("read started");
    std::fs::write(&file, "unseen\n").expect("concurrent update");
    let mut printed = first.to_vec();
    stdout.read_to_end(&mut printed).expect("drain stdout");
    assert!(child.wait().expect("agent exit").success());
    assert_eq!(printed, original.as_bytes());
    let diff = successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"]));
    assert!(diff.contains("+unseen\n"));
}

/// A command run from a working directory that has been deleted reached no daemon: finding the
/// socket began with asking for the working directory, and failed there.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn agent_command_runs_from_a_deleted_working_directory() {
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "hello\n").expect("initial text");
    let config = teamtypev::config::AppConfig {
        base_dir: dir.path().into(),
        ..teamtypev::config::AppConfig::default()
    };
    let document =
        teamtypev::daemon::DocumentActorHandle::new(&config, true, true).expect("starts");
    spawn_editor_listener(&dir.path().join(".teamtypev/socket"), document);
    let gone = tempfile::tempdir().expect("working directory");

    let output = Command::new("sh")
        .args(["-c", "rmdir \"$PWD\"; exec \"$@\"", "teamtypev-test"])
        .arg(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(dir.path())
        .args(["agent-edit", "--file", "note.txt"])
        .args(["--old", "hello", "--new", "world"])
        .current_dir(gone.path())
        .env_remove("TEAMTYPEV_AGENT")
        .output()
        .expect("agent command");

    // Where a process's working directory cannot be deleted, this test shows nothing.
    #[cfg(target_os = "linux")]
    assert!(!gone.path().exists());
    successful(output);
    assert_eq!(
        std::fs::read_to_string(&file).expect("edited file"),
        "world\n"
    );
}

/// More editors than the daemon can serve with the files it may open wait. It once took them until
/// no file was left and stopped then (a panic, and on macOS a crash); it must go on and take
/// connections once some have closed.
#[test]
fn daemon_survives_more_editor_connections_than_it_can_hold() {
    use std::os::unix::net::UnixStream;
    use std::sync::{Arc, Mutex};

    const REFUSAL: &str = "Could not take an editor's connection";

    let dir = tempfile::tempdir().expect("project");
    let metadata = dir.path().join(".teamtypev");
    std::fs::create_dir(&metadata).expect("metadata");
    let mut child = Command::new("sh")
        .args(["-c", "ulimit -n 100; exec \"$@\" 2>&1", "teamtypev-test"])
        .arg(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(dir.path())
        .current_dir(dir.path())
        .args(["share", "--no-join-code"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("daemon");
    // The daemon's output as it comes: it says when it takes a connection and when it cannot.
    let log = Arc::new(Mutex::new(String::new()));
    let output = BufReader::new(child.stdout.take().expect("output"));
    let reader = {
        let log = Arc::clone(&log);
        std::thread::spawn(move || {
            for line in output.lines().map_while(Result::ok) {
                let mut log = log.lock().expect("log");
                log.push_str(&line);
                log.push('\n');
            }
        })
    };
    let said = |text: &str| log.lock().expect("log").matches(text).count();
    let wait_until = |what: &str, done: &dyn Fn() -> bool| {
        let deadline = Instant::now() + Duration::from_secs(30);
        while !done() {
            assert!(
                Instant::now() < deadline,
                "{what} did not happen: {}",
                log.lock().expect("log")
            );
            std::thread::sleep(Duration::from_millis(5));
        }
    };
    let socket = metadata.join("socket");
    wait_until_listening(&mut child, &socket);

    // One connection at a time, each taken before the next is made, until the daemon says that
    // one has to wait.
    let mut held = vec![];
    while said(REFUSAL) == 0 {
        assert!(held.len() < 400, "the limit on open files does not apply");
        let taken = said(" connected.");
        held.push(UnixStream::connect(&socket).expect("connection"));
        wait_until("taking or refusing a connection", &|| {
            said(" connected.") > taken || said(REFUSAL) > 0
        });
    }
    std::thread::sleep(Duration::from_millis(500));
    assert!(
        child.try_wait().expect("daemon status").is_none(),
        "daemon stopped with {} connections: {}",
        held.len(),
        log.lock().expect("log")
    );
    let count = held.len();
    drop(held);
    // Also the one that waited is taken now, and closed.
    wait_until("closing the connections", &|| {
        said(" disconnected.") >= count
    });

    // The daemon says that it takes connections again with the first one it takes.
    assert_serves_editors(&mut child, &socket);
    wait_until("taking connections again", &|| {
        said("Editors can connect again.") > 0
    });
    child.kill().expect("stop daemon");
    let _ = child.wait();
    reader.join().expect("log reader");
}

/// A daemon whose output nobody reads any more (its terminal is gone, the program it was piped
/// into has ended) stopped at its next log line: printing failed, which is a panic.
#[test]
fn daemon_survives_losing_the_reader_of_its_output() {
    let dir = tempfile::tempdir().expect("project");
    let metadata = dir.path().join(".teamtypev");
    std::fs::create_dir(&metadata).expect("metadata");
    let mut child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(dir.path())
        .current_dir(dir.path())
        .args(["share", "--no-join-code"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("daemon");
    let socket = metadata.join("socket");
    wait_until_listening(&mut child, &socket);
    drop(child.stdout.take());
    drop(child.stderr.take());

    // Each editor connection is a log line.
    for _ in 0..3 {
        assert_serves_editors(&mut child, &socket);
    }
    std::thread::sleep(Duration::from_millis(500));
    assert_serves_editors(&mut child, &socket);
    child.kill().expect("stop daemon");
    let _ = child.wait();
}

/// Something else removed the daemon's files, as `git clean -fdx` does. Stopping then ended
/// with a panic about the socket that could not be removed.
#[test]
fn daemon_stops_cleanly_after_its_directory_was_removed() {
    let dir = tempfile::tempdir().expect("project");
    let metadata = dir.path().join(".teamtypev");
    std::fs::create_dir(&metadata).expect("metadata");
    let mut child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(dir.path())
        .current_dir(dir.path())
        .args(["share", "--no-join-code"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("daemon");
    wait_until_listening(&mut child, &metadata.join("socket"));
    // The daemon handles the signal to stop only once it has said that it shares.
    let mut output = BufReader::new(child.stdout.take().expect("output"));
    let mut log = String::new();
    while !log.contains("Keep this running") {
        let read = output.read_line(&mut log).expect("a line");
        assert!(read > 0, "daemon stopped: {log}");
    }
    std::thread::sleep(Duration::from_millis(500));
    std::fs::remove_dir_all(&metadata).expect("remove the daemon's files");

    let stop = Command::new("kill")
        .arg(child.id().to_string())
        .status()
        .expect("kill");
    assert!(stop.success());
    // On macOS the daemon could hang here; it then fails the test instead of the whole CI run.
    let (stopped_tx, stopped_rx) = std::sync::mpsc::channel::<()>();
    let pid = child.id().to_string();
    let deadline = std::thread::spawn(move || {
        if stopped_rx.recv_timeout(Duration::from_secs(30))
            == Err(std::sync::mpsc::RecvTimeoutError::Timeout)
        {
            let _ = Command::new("kill").args(["-9", &pid]).status();
        }
    });
    output
        .read_to_string(&mut log)
        .expect("the rest of the output");
    drop(stopped_tx);
    deadline.join().expect("deadline");
    let rest = child.wait_with_output().expect("daemon output");
    let log = log + &String::from_utf8_lossy(&rest.stderr);
    assert!(log.contains("shutting down"), "{log}");
    assert!(!log.contains("panicked"), "{log}");
    assert_eq!(rest.status.code(), Some(0), "{log}");
}

/// The shared directory is moved away while the daemon runs, and an empty directory is at its
/// path (as a mount point is once its disk went away, or a fresh copy made in its place). The
/// daemon took every file for deleted and told the others so; it must stop instead.
#[test]
fn daemon_stops_when_its_directory_was_replaced() {
    let root = tempfile::tempdir().expect("root");
    let dir = root.path().join("p");
    std::fs::create_dir_all(dir.join(".teamtypev")).expect("metadata");
    std::fs::write(dir.join("note.txt"), "kept\n").expect("file");
    let mut child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(&dir)
        .current_dir(root.path())
        .args(["share", "--no-join-code"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("daemon");
    wait_until_listening(&mut child, &dir.join(".teamtypev/socket"));
    let mut output = BufReader::new(child.stdout.take().expect("output"));
    let mut log = String::new();
    while !log.contains("Keep this running") {
        let read = output.read_line(&mut log).expect("a line");
        assert!(read > 0, "daemon stopped: {log}");
    }

    let moved = root.path().join("m");
    std::fs::rename(&dir, &moved).expect("move the directory away");
    std::fs::create_dir(&dir).expect("an empty directory in its place");
    // An editor that connects makes the daemon act.
    let editor = std::os::unix::net::UnixStream::connect(moved.join(".teamtypev/socket"));

    let deadline = Instant::now() + Duration::from_secs(20);
    let status = loop {
        if let Some(status) = child.try_wait().expect("daemon status") {
            break status;
        }
        assert!(Instant::now() < deadline, "the daemon goes on");
        std::thread::sleep(Duration::from_millis(50));
    };
    drop(editor);
    output
        .read_to_string(&mut log)
        .expect("the rest of the output");
    assert_eq!(status.code(), Some(1), "{log}");
    assert!(
        log.contains("is no longer the directory that TeamTypeV was started in"),
        "{log}"
    );
    assert!(!log.contains("Removing"), "{log}");
    assert_eq!(
        std::fs::read_to_string(moved.join("note.txt")).expect("the moved file"),
        "kept\n"
    );
    assert_eq!(std::fs::read_dir(&dir).expect("old path").count(), 0);
}

fn wait_until_listening(daemon: &mut std::process::Child, socket: &Path) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while std::os::unix::net::UnixStream::connect(socket).is_err() {
        assert!(Instant::now() < deadline, "the daemon never listened");
        assert!(
            daemon.try_wait().expect("daemon status").is_none(),
            "daemon stopped before listening"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// A new connection is served: the daemon answers a line that is no request.
fn assert_serves_editors(daemon: &mut std::process::Child, socket: &Path) {
    use std::io::{BufRead, BufReader, Write};

    let mut editor = std::os::unix::net::UnixStream::connect(socket).expect("connection");
    editor
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("timeout");
    editor.write_all(b"not a request\n").expect("write");
    let mut answer = String::new();
    let read = BufReader::new(&editor).read_line(&mut answer);
    assert!(
        daemon.try_wait().expect("daemon status").is_none(),
        "daemon stopped"
    );
    read.expect("an answer");
    assert!(answer.contains("Invalid request"), "{answer}");
}

#[test]
fn an_older_programs_crash_keeps_offline_saves_and_starts() {
    let dir = tempfile::tempdir().expect("project");
    let metadata = dir.path().join(".teamtypev");
    std::fs::create_dir(&metadata).expect("metadata");
    let mut doc = teamtypev::document::Document::default();
    doc.set_file(
        teamtypev::document::Content::String("shared before crash\n".into()),
        &teamtypev::path::RelativePath::new("note.txt"),
    );
    std::fs::write(metadata.join("doc"), doc.save()).expect("persisted document");
    std::fs::write(metadata.join("open-files"), "note.txt\n").expect("crash marker");
    std::fs::write(dir.path().join("note.txt"), "offline save\n").expect("new saved text");
    let mut child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(dir.path())
        .current_dir(dir.path())
        .args(["share", "--no-join-code"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("restart daemon");
    // Give the daemon time to restore or rescan; it must keep running and keep the save.
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        assert!(
            child.try_wait().expect("daemon status").is_none(),
            "daemon stopped"
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join("note.txt")).expect("saved file"),
            "offline save\n"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
    child.kill().expect("stop daemon");
    let output = child.wait_with_output().expect("daemon output");
    let log = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    assert!(
        log.contains("The saved data has the form of this version now"),
        "{log}"
    );
}

#[tokio::test]
async fn an_older_programs_text_that_matches_is_not_written_again() {
    let dir = tempfile::tempdir().expect("project");
    let metadata = dir.path().join(".teamtypev");
    std::fs::create_dir(&metadata).expect("metadata");
    let mut doc = teamtypev::document::Document::default();
    doc.set_file(
        teamtypev::document::Content::String("shared\n".into()),
        &teamtypev::path::RelativePath::new("note.txt"),
    );
    std::fs::write(metadata.join("doc"), doc.save()).expect("persisted history");
    std::fs::write(metadata.join("open-files"), "note.txt\n").expect("recovery list");
    std::fs::write(dir.path().join("note.txt"), "shared\n").expect("matching saved file");
    let modified = std::fs::metadata(dir.path().join("note.txt"))
        .expect("metadata")
        .modified()
        .expect("mtime");
    let config = teamtypev::config::AppConfig {
        base_dir: dir.path().into(),
        ..teamtypev::config::AppConfig::default()
    };
    let _document =
        teamtypev::daemon::DocumentActorHandle::new(&config, false, true).expect("starts");
    assert_eq!(
        std::fs::metadata(dir.path().join("note.txt"))
            .expect("metadata")
            .modified()
            .expect("mtime"),
        modified
    );
}

#[test]
fn read_and_diff_keep_independent_snapshots_and_do_not_advance_on_diff() {
    let dir = tempfile::tempdir().expect("temporary project");
    std::fs::create_dir(dir.path().join("sub")).expect("nested files");
    let file = dir.path().join("sub/note.txt");
    std::fs::write(&file, "one\n").expect("initial file");
    assert_eq!(
        successful(agent(
            dir.path(),
            &["agent-read", "--file", "sub/note.txt", "--agent", "ann"]
        )),
        "one\n"
    );
    std::fs::write(&file, "two\n").expect("changed file");
    assert_eq!(
        successful(agent(
            dir.path(),
            &["agent-read", "--file", "sub/note.txt", "--agent", "bob"]
        )),
        "two\n"
    );
    let args = ["agent-diff", "--agent", "ann"];
    let diff = successful(agent(dir.path(), &args));
    assert_eq!(
        diff,
        "--- sub/note.txt (last read or written)\n+++ sub/note.txt (now)\n@@ -1 +1 @@\n-one\n+two\n"
    );
    assert_eq!(successful(agent(dir.path(), &args)), diff);
    assert_eq!(
        successful(agent(dir.path(), &["agent-diff", "--agent", "bob"])),
        ""
    );
    successful(agent(
        dir.path(),
        &["agent-read", "--file", "sub/note.txt", "--agent", "ann"],
    ));
    assert_eq!(successful(agent(dir.path(), &args)), "");
    std::fs::remove_file(&file).expect("delete tracked file");
    assert_eq!(
        successful(agent(dir.path(), &args)),
        "--- sub/note.txt (last read or written)\n+++ sub/note.txt (now)\n@@ -1 +0,0 @@\n-two\n"
    );
}

#[test]
fn explicit_diff_reports_missing_snapshot_and_filters_other_files() {
    let dir = tempfile::tempdir().expect("temporary project");
    for file in ["a.txt", "b.txt"] {
        std::fs::write(dir.path().join(file), "before\n").expect("initial file");
        successful(agent(dir.path(), &["agent-read", "--file", file]));
        std::fs::write(dir.path().join(file), "after\n").expect("changed file");
    }
    let diff = successful(agent(dir.path(), &["agent-diff", "--file", "a.txt"]));
    assert!(diff.contains("--- a.txt (last read or written)"));
    assert!(!diff.contains("b.txt"));
    assert_eq!(
        successful(agent(dir.path(), &["agent-diff", "--file", "missing.txt"])),
        "No snapshot of missing.txt for agent; use agent-read first.\n"
    );
}

#[test]
fn rejected_edits_preserve_file_and_snapshot() {
    let dir = tempfile::tempdir().expect("temporary project");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "old old\n").expect("initial file");
    successful(agent(dir.path(), &["agent-read", "--file", "note.txt"]));
    for (old, message) in [
        ("old", "occurs 2 times"),
        ("absent", "not in the file"),
        ("", "text to replace is empty"),
    ] {
        let output = agent(
            dir.path(),
            &[
                "agent-edit",
                "--file",
                "note.txt",
                "--old",
                old,
                "--new",
                "replacement",
            ],
        );
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains(message));
        assert_eq!(
            std::fs::read_to_string(&file).expect("unchanged file"),
            "old old\n"
        );
        assert_eq!(
            successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"])),
            ""
        );
    }
    let output = agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "missing.txt",
            "--old",
            "x",
            "--new",
            "y",
        ],
    );
    assert!(!output.status.success());
    assert!(!dir.path().join("missing.txt").exists());
    assert!(
        !dir.path()
            .join(".teamtypev/agent-snapshots/agent/missing.txt")
            .exists()
    );
}

#[test]
fn unchanged_edit_updates_snapshot_without_daemon() {
    let dir = tempfile::tempdir().expect("temporary project");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "before\n").expect("initial file");
    successful(agent(dir.path(), &["agent-read", "--file", "note.txt"]));
    std::fs::write(&file, "after\n").expect("changed file");
    successful(agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "after",
            "--new",
            "after",
        ],
    ));
    assert_eq!(
        successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"])),
        ""
    );
    assert_eq!(
        std::fs::read_to_string(file).expect("unchanged file"),
        "after\n"
    );
}

/// A fake daemon that holds `daemon_text` while the disk has "disk content\n": it answers the
/// agent's open with a catch-up edit, then follows the protocol. Returns the lines the agent sent
/// after the barrier.
fn fake_daemon_with_other_text(
    dir: &Path,
    catch_up: serde_json::Value,
) -> std::thread::JoinHandle<Vec<serde_json::Value>> {
    let listener = UnixListener::bind(dir.join(".teamtypev/socket")).expect("daemon socket");
    listener.set_nonblocking(true).expect("nonblocking accept");
    std::thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut socket = loop {
            match listener.accept() {
                Ok((socket, _)) => break socket,
                Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                    assert!(Instant::now() < deadline, "agent did not connect");
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(error) => panic!("agent connection failed: {error}"),
            }
        };
        socket
            .set_nonblocking(false)
            .expect("blocking protocol reads");
        socket
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("socket timeout");
        let mut reader = BufReader::new(socket.try_clone().expect("read socket"));
        let mut read = || {
            let mut line = String::new();
            let count = reader.read_line(&mut line).expect("agent line");
            (count != 0)
                .then(|| serde_json::from_str::<serde_json::Value>(&line).expect("agent JSON"))
        };
        assert_eq!(read().expect("question")["method"], "daemonWriter");
        // Another's cursor, which a daemon tells a new editor before it answers.
        writeln!(
            socket,
            r#"{{"jsonrpc":"2.0","method":"cursor","params":{{}}}}"#
        )
        .expect("cursor");
        writeln!(
            socket,
            r#"{{"jsonrpc":"2.0","id":0,"result":{{"namedEdits":1}}}}"#
        )
        .expect("answer");
        let open = read().expect("open request");
        assert_eq!(open["method"], "open");
        assert_eq!(open["params"]["content"], "disk content\n");
        let barrier = read().expect("barrier request");
        assert_eq!(barrier["method"], "cursor");
        let mut catch_up = catch_up;
        catch_up["params"]["uri"] = open["params"]["uri"].clone();
        writeln!(socket, "{catch_up}").expect("catch-up edit");
        writeln!(socket, r#"{{"jsonrpc":"2.0","id":2,"result":"success"}}"#)
            .expect("barrier response");
        let mut after = vec![];
        while let Some(message) = read() {
            let id = message["id"].clone();
            after.push(message);
            writeln!(
                socket,
                r#"{{"jsonrpc":"2.0","id":{id},"result":"success"}}"#
            )
            .expect("response");
        }
        after
    })
}

fn insert_at_line_start(text: &str) -> serde_json::Value {
    serde_json::json!({"jsonrpc": "2.0", "method": "edit", "params": {"uri": "", "revision": 0, "delta": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}}, "replacement": text}]}})
}

/// The daemon holds other text than the disk (a participant typed, or a Git command defers writes):
/// the edit is computed on the daemon's text and sent as an editor that has seen the catch-up
/// edit, so nothing the daemon holds is overwritten and the edit is not rejected.
#[test]
fn edit_applies_on_top_of_the_daemons_other_text() {
    let dir = tempfile::tempdir().expect("temporary project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata directory");
    std::fs::write(dir.path().join("note.txt"), "disk content\n").expect("initial file");
    successful(agent(dir.path(), &["agent-read", "--file", "note.txt"]));
    let server = fake_daemon_with_other_text(dir.path(), insert_at_line_start("typed "));
    let output = agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "disk",
            "--new",
            "replacement",
        ],
    );
    let after = server.join().expect("protocol assertions");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(after[0]["method"], "edit");
    assert_eq!(
        after[0]["params"]["revision"], 1,
        "the agent has seen the catch-up edit"
    );
    // The daemon's text is "typed disk content\n"; "disk" starts at column 6.
    assert_eq!(
        after[0]["params"]["delta"][0]["range"]["start"]["character"],
        6
    );
    assert_eq!(after[0]["params"]["delta"][0]["replacement"], "replacement");
    assert_eq!(after[1]["method"], "close");
}

#[test]
fn edit_says_which_text_differs_when_the_target_is_gone_from_the_daemons_text() {
    let dir = tempfile::tempdir().expect("temporary project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata directory");
    std::fs::write(dir.path().join("note.txt"), "disk content\n").expect("initial file");
    successful(agent(dir.path(), &["agent-read", "--file", "note.txt"]));
    // The participant replaced "disk" with "peer".
    let catch_up = serde_json::json!({"jsonrpc": "2.0", "method": "edit", "params": {"uri": "", "revision": 0, "delta": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 4}}, "replacement": "peer"}]}});
    let server = fake_daemon_with_other_text(dir.path(), catch_up);
    let output = agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "disk",
            "--new",
            "replacement",
        ],
    );
    server.join().expect("protocol assertions");
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("the text to replace is not in the file"),
        "{stderr}"
    );
    assert!(
        stderr.contains("the daemon's text of the file differs from the disk's, first difference at line 1, column 1"),
        "{stderr}"
    );
    assert!(
        stderr.contains("Git command forwarded through TeamTypeV"),
        "{stderr}"
    );
    assert_eq!(
        std::fs::read_to_string(dir.path().join("note.txt")).expect("unchanged disk content"),
        "disk content\n"
    );
    assert_eq!(
        successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"])),
        ""
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn outside_write_before_watcher_delivery_survives_an_editor_edit() {
    use teamtypev::types::{RevisionedEditorTextDelta, RevisionedTextDelta};
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "base\n").expect("initial text");
    let config = teamtypev::config::AppConfig {
        base_dir: dir.path().into(),
        ..Default::default()
    };
    let document =
        teamtypev::daemon::DocumentActorHandle::new(&config, true, true).expect("starts");
    let socket = dir.path().join(".teamtypev/socket");
    spawn_editor_listener(&socket, document);
    let mut editor = std::os::unix::net::UnixStream::connect(socket).expect("editor");
    editor
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("timeout");
    let mut reader = BufReader::new(editor.try_clone().expect("reader"));
    let uri = format!("file://{}", file.display());
    writeln!(
        editor,
        "{}",
        serde_json::json!({"jsonrpc":"2.0", "id":1, "method":"open", "params":{
            "uri":uri, "content":"base\n", "daemonWrites":true
        }})
    )
    .expect("open");
    let mut line = String::new();
    reader.read_line(&mut line).expect("opened");
    assert!(
        serde_json::from_str::<serde_json::Value>(&line)
            .expect("response")
            .get("error")
            .is_none()
    );
    std::fs::write(&file, "base\noutside\n").expect("outside write without a watcher event");
    writeln!(editor, "{}", serde_json::json!({"jsonrpc":"2.0", "id":2, "method":"edit", "params":{
        "uri":uri, "revision":0, "delta":[{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":0}},"replacement":"typed\n"}]
    }})).expect("type concurrently");
    let mut buffer = "typed\nbase\n".to_owned();
    // The daemon takes it once the file is quiet; the timeout of the socket ends the wait.
    while buffer != "typed\nbase\noutside\n" {
        line.clear();
        assert!(reader.read_line(&mut line).expect("message") > 0);
        let message: serde_json::Value = serde_json::from_str(&line).expect("JSON");
        assert!(message.get("error").is_none(), "{message}");
        if message["method"] == "edit" && message["params"]["revision"] == 1 {
            let edit: RevisionedEditorTextDelta =
                serde_json::from_value(message["params"].clone()).expect("delta");
            buffer = RevisionedTextDelta::try_from_rev_ed_delta(edit, &buffer)
                .expect("convert delta")
                .delta
                .apply_to(&buffer)
                .expect("apply delta");
        }
    }
    let deadline = Instant::now() + Duration::from_secs(5);
    while std::fs::read_to_string(&file).expect("disk") != buffer {
        assert!(Instant::now() < deadline, "not written");
        tokio::time::sleep(Duration::from_millis(10)).await;
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn daemon_owned_file_saves_the_agents_write_with_an_open_editor() {
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "hello\n").expect("initial text");
    let config = teamtypev::config::AppConfig {
        base_dir: dir.path().into(),
        ..teamtypev::config::AppConfig::default()
    };
    let document =
        teamtypev::daemon::DocumentActorHandle::new(&config, true, true).expect("starts");
    let socket = dir.path().join(".teamtypev/socket");
    spawn_editor_listener(&socket, document);
    let mut editor = std::os::unix::net::UnixStream::connect(socket).expect("editor connection");
    editor
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("editor timeout");
    let open = serde_json::json!({"jsonrpc":"2.0", "id":1, "method":"open", "params":{
        "uri": format!("file://{}", file.display()), "content":"hello\n", "daemonWrites":true
    }});
    writeln!(editor, "{open}").expect("open file");
    let mut reader = BufReader::new(editor.try_clone().expect("editor reader"));
    let mut line = String::new();
    reader.read_line(&mut line).expect("open response");
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&line).expect("response")["id"],
        1
    );
    successful(agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "hello",
            "--new",
            "world",
        ],
    ));
    assert_eq!(
        std::fs::read_to_string(&file).expect("editor owns saves"),
        "world\n"
    );
    let diff = successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"]));
    assert_eq!(diff, "");
    assert_eq!(
        successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"])),
        ""
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn edit_through_document_daemon_persists_and_refreshes_snapshot() {
    let dir = tempfile::tempdir().expect("temporary project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata directory");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "α before\nkeep\n").expect("initial file");
    successful(agent(dir.path(), &["agent-read", "--file", "note.txt"]));
    let config = teamtypev::config::AppConfig {
        base_dir: dir.path().into(),
        ..teamtypev::config::AppConfig::default()
    };
    let document =
        teamtypev::daemon::DocumentActorHandle::new(&config, true, true).expect("starts");
    spawn_editor_listener(&dir.path().join(".teamtypev/socket"), document);
    successful(agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "before",
            "--new",
            "after🙂",
        ],
    ));
    assert_eq!(
        std::fs::read_to_string(&file).expect("saved edit"),
        "α after🙂\nkeep\n"
    );
    assert_eq!(
        successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"])),
        ""
    );
    std::fs::write(&file, "α after🙂\nchanged\n").expect("later change");
    let diff = successful(agent(dir.path(), &["agent-diff", "--file", "note.txt"]));
    assert!(diff.contains("-keep\n+changed\n"), "{diff}");
    assert!(!diff.contains("before"), "{diff}");
}

/// An editor whose process is stopped (SIGSTOP) takes nothing from its socket. The others go on, and
/// once it runs again it reads everything up to the moment it was disconnected, then the end.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_stopped_editor_delays_nobody_and_is_disconnected() {
    const N_EDITS: usize = 4000;
    struct KillOnDrop(std::process::Child);
    impl Drop for KillOnDrop {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "").expect("initial text");
    let config = teamtypev::config::AppConfig {
        base_dir: dir.path().into(),
        max_waiting_bytes: Some(100_000),
        ..teamtypev::config::AppConfig::default()
    };
    let document =
        teamtypev::daemon::DocumentActorHandle::new(&config, true, true).expect("starts");
    let socket = dir.path().join(".teamtypev/socket");
    spawn_editor_listener(&socket, document);
    let uri = format!("file://{}", file.display());
    let open = serde_json::json!({"jsonrpc":"2.0", "id":0, "method":"open", "params":{
        "uri": uri, "content":"", "daemonWrites":true
    }})
    .to_string();

    let mut stopped = KillOnDrop(
        Command::new(env!("CARGO_BIN_EXE_teamtypev"))
            .arg("client")
            .current_dir(dir.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("teamtypev client"),
    );
    let mut to_client = stopped.0.stdin.take().expect("stdin");
    write!(to_client, "Content-Length: {}\r\n\r\n{open}", open.len()).expect("open file");
    let mut from_client = BufReader::new(stopped.0.stdout.take().expect("stdout"));
    let mut next_message = || {
        let mut header = String::new();
        if from_client.read_line(&mut header).expect("header") == 0 {
            return None;
        }
        let length = header.trim().strip_prefix("Content-Length: ");
        let length: usize = length.expect("length").parse().expect("number");
        let mut message = vec![0; "\r\n".len() + length];
        from_client.read_exact(&mut message).expect("message");
        Some(serde_json::from_slice::<serde_json::Value>(&message).expect("JSON"))
    };
    assert_eq!(next_message().expect("open answer")["result"], "success");
    let signal = |name: &str| {
        let pid = stopped.0.id().to_string();
        let sent = Command::new("kill").args([name, &pid]).status();
        assert!(sent.expect("kill").success());
    };
    signal("-STOP");

    let mut editor = std::os::unix::net::UnixStream::connect(socket).expect("editor connection");
    editor
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("editor timeout");
    let answers = BufReader::new(editor.try_clone().expect("editor reader"));
    let mut answers = answers.lines();
    writeln!(editor, "{open}").expect("open file");
    for n in 1..=N_EDITS {
        let answer = answers
            .next()
            .expect("connected")
            .expect("answered in time");
        assert!(answer.contains("success"), "before edit {n}: {answer}");
        let edit = serde_json::json!({"jsonrpc":"2.0", "id":n, "method":"edit", "params":{
            "uri": uri, "revision":0, "delta":[{"replacement":"x", "range":{
                "start":{"line":0, "character":0}, "end":{"line":0, "character":0}
            }}]
        }});
        writeln!(editor, "{edit}").expect("edit");
    }
    let answer = answers
        .next()
        .expect("connected")
        .expect("answered in time");
    assert!(answer.contains("success"), "{answer}");
    let save = serde_json::json!({"jsonrpc":"2.0", "id":"save", "method":"save", "params":{
        "uri": uri
    }});
    writeln!(editor, "{save}").expect("save");
    let answer = answers
        .next()
        .expect("connected")
        .expect("answered in time");
    assert!(answer.contains("success"), "{answer}");
    assert_eq!(
        std::fs::read_to_string(&file).expect("disk"),
        "x".repeat(N_EDITS)
    );

    signal("-CONT");
    let n_received = std::iter::from_fn(&mut next_message)
        .inspect(|message| assert_eq!(message["method"], "edit", "{message}"))
        .count();
    assert!(
        (100..N_EDITS).contains(&n_received),
        "{n_received} edits received"
    );
    assert!(stopped.0.wait().expect("client exit").success());
}

/// `teamtypev perf` prints the latest session's timeline and totals from the bounded log in
/// `.teamtypev`, and a command that starts the daemon-free paths records itself there.
#[test]
fn perf_prints_the_recorded_timeline_and_agent_commands_record_themselves() {
    let dir = tempfile::tempdir().expect("temporary project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata directory");
    assert!(
        successful(agent(dir.path(), &["perf"])).contains("No timing records yet"),
        "an empty directory has no records"
    );
    std::fs::write(dir.path().join("note.txt"), "text\n").expect("file");
    successful(agent(dir.path(), &["agent-read", "--file", "note.txt"]));
    // An edit that changes nothing finishes without a daemon and records its duration.
    successful(agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "text",
            "--new",
            "text",
        ],
    ));
    let report = successful(agent(dir.path(), &["perf"]));
    assert!(report.contains("proc.start"), "{report}");
    assert!(report.contains("agent_edit.run"), "{report}");
    assert!(report.contains("Totals since start"), "{report}");
    let log = dir.path().join(".teamtypev/perf.log");
    let text = std::fs::read_to_string(log).expect("perf log");
    assert!(
        !text.contains("note.txt"),
        "file names must not be recorded: {text}"
    );
    assert!(
        !text.contains(&dir.path().display().to_string()),
        "paths must not be recorded: {text}"
    );
}

/// The help pages are reachable from the main help, and `guide files` names the fix for images
/// that a `.gitignore` hides.
#[test]
fn guide_is_pointed_to_from_the_help_and_explains_hidden_images() {
    let dir = tempfile::tempdir().expect("project");
    for args in [&["--help"][..], &["share", "--help"], &["join", "--help"]] {
        let output = successful(agent(dir.path(), args));
        assert!(output.contains("teamtypev guide"), "{args:?}: {output}");
    }
    let page = successful(agent(dir.path(), &["guide", "images"]));
    assert!(
        page.contains(".teamtypevignore") && page.contains("!*.png"),
        "{page}"
    );
    let index = successful(agent(dir.path(), &["guide"]));
    assert!(index.contains("files") && index.contains("slow"), "{index}");
    let unknown = agent(dir.path(), &["guide", "nonsense"]);
    assert!(!unknown.status.success());
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("No help page called"));
    assert!(
        !dir.path()
            .join(".teamtypev")
            .read_dir()
            .is_ok_and(|mut d| d.next().is_some()),
        "reading help must not change the directory"
    );
}

/// Runs `teamtypev` in `directory` as it is, answering its questions with `answers`.
fn teamtypev_in(directory: &Path, args: &[&str], answers: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .args(args)
        .current_dir(directory)
        .env_remove("RUST_LOG")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run teamtypev");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(answers.as_bytes())
        // A command that asks nothing ends without reading its input: writing may then fail.
        .or_else(|err| match err.kind() {
            std::io::ErrorKind::BrokenPipe => Ok(()),
            _ => Err(err),
        })
        .expect("answer");
    child.wait_with_output().expect("teamtypev exit")
}

/// Only `share` and `join` make a directory a shared one. Every other command run in the wrong
/// place says so, instead of asking whether to start collaborating there.
#[test]
fn commands_that_need_a_shared_directory_neither_ask_nor_create_one() {
    let dir = tempfile::tempdir().expect("directory");
    for args in [
        &["history", "list", "note.txt"][..],
        &["agent-read", "--file", "note.txt"],
        &["agent-diff"],
        &["client"],
    ] {
        let output = teamtypev_in(dir.path(), args, "y\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{args:?}");
        assert!(
            stderr.contains("is not a shared directory"),
            "{args:?}: {stderr}"
        );
        assert!(stderr.contains("teamtypev share"), "{args:?}: {stderr}");
        assert!(output.stdout.is_empty(), "{args:?} asked: {output:?}");
        assert!(!dir.path().join(".teamtypev").exists(), "{args:?}");
    }
}

/// A join code works once. Declining to join from a directory that has files must therefore
/// happen before the code is looked up and before anything is created, with one question; and a
/// join without a code says where codes come from.
#[test]
fn join_asks_before_using_the_code_and_explains_a_missing_code() {
    let dir = tempfile::tempdir().expect("directory");
    std::fs::write(dir.path().join("mine.txt"), "keep me").expect("local file");
    for answers in ["n\n", "\n"] {
        let declined = teamtypev_in(dir.path(), &["join", "1-not-looked-up"], answers);
        let stdout = String::from_utf8_lossy(&declined.stdout);
        let stderr = String::from_utf8_lossy(&declined.stderr);
        assert!(!declined.status.success());
        assert!(stdout.contains("is not empty"), "{stdout}");
        assert_eq!(stdout.matches("(y/N):").count(), 1, "{stdout}");
        assert!(
            stdout.contains("Join from this directory anyway? (y/N):"),
            "{stdout}"
        );
        assert!(stderr.contains("Not joined"), "{stderr}");
        assert!(
            !stderr.contains("1-not-looked-up"),
            "the code was looked up: {stderr}"
        );
        assert!(
            !stdout.contains('\u{1b}'),
            "colors in redirected output: {stdout:?}"
        );
        assert!(!dir.path().join(".teamtypev").exists());
    }
    assert_eq!(
        std::fs::read_to_string(dir.path().join("mine.txt")).expect("local file"),
        "keep me"
    );

    let empty = tempfile::tempdir().expect("directory");
    std::fs::create_dir(empty.path().join(".teamtypev")).expect("metadata");
    let missing = teamtypev_in(empty.path(), &["join"], "");
    let stderr = String::from_utf8_lossy(&missing.stderr);
    assert!(!missing.status.success());
    assert!(stderr.contains("No join code given"), "{stderr}");
    assert!(stderr.contains("teamtypev join CODE"), "{stderr}");
}

/// Declining the first-run question of `share` changes nothing and says how to go on.
#[test]
fn share_asks_before_making_a_directory_shared() {
    let dir = tempfile::tempdir().expect("directory");
    let declined = teamtypev_in(dir.path(), &["share"], "\n");
    let stdout = String::from_utf8_lossy(&declined.stdout);
    let stderr = String::from_utf8_lossy(&declined.stderr);
    assert!(!declined.status.success());
    assert!(stdout.starts_with("Share '"), "{stdout}");
    assert!(stdout.contains(".teamtypev/ directory"), "{stdout}");
    assert!(stderr.contains("Nothing was changed"), "{stderr}");
    assert!(!dir.path().join(".teamtypev").exists());
}

/// An emptied file comes back with `history restore`, and every version says who made it and when.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn history_lists_shows_and_restores_an_emptied_file() {
    let dir = tempfile::tempdir().expect("temporary project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata directory");
    let file = dir.path().join("note.txt");
    std::fs::write(&file, "first line\nsecond line\n").expect("initial file");
    let config = teamtypev::config::AppConfig {
        base_dir: dir.path().into(),
        username: Some("alice".into()),
        ..teamtypev::config::AppConfig::default()
    };
    let document =
        teamtypev::daemon::DocumentActorHandle::new(&config, true, true).expect("starts");
    spawn_editor_listener(&dir.path().join(".teamtypev/socket"), document);
    successful(agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "second",
            "--new",
            "2nd",
        ],
    ));
    successful(agent(
        dir.path(),
        &[
            "agent-edit",
            "--file",
            "note.txt",
            "--old",
            "first line\n2nd line\n",
            "--new",
            "",
        ],
    ));
    assert_eq!(std::fs::read_to_string(&file).expect("emptied"), "");
    let list = successful(agent(dir.path(), &["history", "list", "note.txt"]));
    assert!(list.contains("alice"), "{list}");
    assert!(!list.contains("no time"), "{list}");
    let lines: Vec<_> = list.lines().collect();
    assert!(lines.len() >= 2, "{list}");
    let count = lines.len();
    assert_eq!(
        successful(agent(
            dir.path(),
            &[
                "history",
                "show",
                "note.txt",
                "--at",
                &(count - 1).to_string()
            ]
        )),
        "first line\n2nd line\n"
    );
    let diff = successful(agent(dir.path(), &["history", "diff", "note.txt"]));
    assert!(diff.contains("-first line\n-2nd line\n"), "{diff}");
    let dry = successful(agent(
        dir.path(),
        &[
            "history",
            "restore",
            "note.txt",
            "--at",
            &(count - 1).to_string(),
        ],
    ));
    assert!(dry.contains("Not restored"), "{dry}");
    assert_eq!(std::fs::read_to_string(&file).expect("still empty"), "");
    successful(agent(
        dir.path(),
        &[
            "history",
            "restore",
            "note.txt",
            "--at",
            &(count - 1).to_string(),
            "--yes",
        ],
    ));
    assert_eq!(
        std::fs::read_to_string(&file).expect("restored"),
        "first line\n2nd line\n"
    );
    let after = successful(agent(dir.path(), &["history", "list", "note.txt"]));
    assert!(
        after.lines().count() > count,
        "restoring adds a version: {after}"
    );
}

struct Daemon(std::process::Child);

impl Drop for Daemon {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

impl Daemon {
    fn share(directory: &Path) -> Self {
        let child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
            .arg("--directory")
            .arg(directory)
            .current_dir(directory)
            .args(["share", "--no-join-code"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("daemon");
        let mut daemon = Self(child);
        wait_until_listening(&mut daemon.0, &directory.join(".teamtypev/socket"));
        daemon
    }

    fn signal(&self, signal: nix::sys::signal::Signal) {
        let pid = nix::unistd::Pid::from_raw(self.0.id().try_into().expect("process id"));
        nix::sys::signal::kill(pid, signal).expect("signal the daemon");
    }
}

/// A shared directory whose file holds `mark`, with its daemon.
fn shared_mark() -> (tempfile::TempDir, Daemon) {
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    std::fs::write(dir.path().join("note.txt"), "one mark two\n").expect("file");
    let daemon = Daemon::share(dir.path());
    (dir, daemon)
}

#[derive(Clone, Copy, Debug)]
enum HeldAt {
    /// The edit, before the daemon gets it.
    Sending,
    /// The daemon's answer that it has the edit.
    Applied,
    /// A rerun's question whether the daemon has the edit of an earlier run.
    Asking,
}

/// Stands between the next command and the daemon until the message of `HeldAt`, and holds that.
struct Held {
    reached: std::sync::mpsc::Receiver<()>,
    /// Whether to pass the held message on, or to cut the connection.
    go: std::sync::mpsc::Sender<bool>,
}

impl Held {
    fn new(directory: &Path, at: HeldAt) -> Self {
        use std::os::unix::net::UnixStream;
        let socket = directory.join(".teamtypev/socket");
        let real = directory.join(".teamtypev/real");
        std::fs::rename(&socket, &real).expect("move the daemon's socket");
        let listener = UnixListener::bind(&socket).expect("proxy socket");
        let (reach, reached) = std::sync::mpsc::channel();
        let (go, going) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let (agent, _) = listener.accept().expect("the command");
            let daemon = UnixStream::connect(&real).expect("the daemon");
            // Later connections, also to a daemon that starts anew, do not come here.
            std::fs::rename(&real, &socket).expect("put the socket back");
            let relay =
                |from: &UnixStream,
                 mut to: &UnixStream,
                 held: Option<(&str, &std::sync::mpsc::Receiver<bool>)>| {
                    for line in BufReader::new(from).lines().map_while(Result::ok) {
                        if let Some((mark, going)) = held
                            && line.contains(mark)
                        {
                            reach.send(()).expect("test");
                            if !going.recv().unwrap_or(false) {
                                break;
                            }
                        }
                        if writeln!(to, "{line}").is_err() {
                            break;
                        }
                    }
                    let _ = from.shutdown(std::net::Shutdown::Both);
                    let _ = to.shutdown(std::net::Shutdown::Both);
                };
            let (up, down) = match at {
                HeldAt::Sending => (Some((r#""method":"edit""#, &going)), None),
                HeldAt::Applied => (None, Some(r#""id":3"#)),
                HeldAt::Asking => (Some((r#""method":"applied""#, &going)), None),
            };
            std::thread::scope(|scope| {
                if let Some(mark) = down {
                    scope.spawn(|| relay(&agent, &daemon, None));
                    relay(&daemon, &agent, Some((mark, &going)));
                } else {
                    std::thread::scope(|inner| {
                        inner.spawn(|| {
                            for line in BufReader::new(&daemon).lines().map_while(Result::ok) {
                                if writeln!(&agent, "{line}").is_err() {
                                    break;
                                }
                            }
                        });
                        relay(&agent, &daemon, up);
                    });
                }
            });
        });
        Self { reached, go }
    }

    fn wait(&self) {
        self.reached
            .recv_timeout(Duration::from_secs(20))
            .expect("the message to hold");
    }
}

fn edit_args<'a>(old: &'a str, new: &'a str) -> [&'a str; 7] {
    [
        "agent-edit",
        "--file",
        "note.txt",
        "--old",
        old,
        "--new",
        new,
    ]
}

fn spawn_edit(directory: &Path, new: &str) -> std::process::Child {
    spawn(directory, &edit_args("mark", new))
}

fn spawn(directory: &Path, args: &[&str]) -> std::process::Child {
    Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(directory)
        .current_dir(directory)
        .env_remove("TEAMTYPEV_AGENT")
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("teamtypev")
}

/// Whether it succeeded, and what it said.
fn finish(edit: std::process::Child) -> (bool, String) {
    let output = edit.wait_with_output().expect("agent-edit ends");
    let said = String::from_utf8_lossy(&output.stderr).into_owned();
    (output.status.success(), said)
}

fn edit_mark(directory: &Path, new: &str) -> (bool, String) {
    finish(spawn_edit(directory, new))
}

fn note(directory: &Path) -> String {
    std::fs::read_to_string(directory.join("note.txt")).expect("note")
}

fn wait_for_note(directory: &Path, text: &str) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while note(directory) != text {
        assert!(Instant::now() < deadline, "the file: {:?}", note(directory));
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// Runs an edit that is killed once the daemon has it, before it can tell.
fn interrupted_edit(directory: &Path, new: &str) {
    interrupted(directory, &edit_args("mark", new));
}

fn interrupted(directory: &Path, args: &[&str]) {
    let held = Held::new(directory, HeldAt::Applied);
    let mut edit = spawn(directory, args);
    held.wait();
    edit.kill().expect("kill the edit");
    let _ = edit.wait();
    held.go.send(false).expect("proxy");
}

const ALREADY: &str = "had already made this edit";

// 🧑 "success means that the edit is in the shared text, once; failure means that it is not"
#[test]
fn a_daemon_killed_during_an_edit_leaves_a_true_answer() {
    for (at, is_in) in [(HeldAt::Applied, true), (HeldAt::Sending, false)] {
        let (dir, daemon) = shared_mark();
        let held = Held::new(dir.path(), at);
        let edit = spawn_edit(dir.path(), "mark+X");
        held.wait();
        drop(daemon);
        held.go.send(false).expect("proxy");
        let (succeeded, said) = finish(edit);
        assert_eq!(succeeded, is_in, "{at:?}: {said}");
        assert!(is_in || said.contains("Nothing was changed"), "{said}");
        let _daemon = Daemon::share(dir.path());
        let text = if is_in {
            "one mark+X two\n"
        } else {
            "one mark two\n"
        };
        wait_for_note(dir.path(), text);
    }
}

// 🧑 "a killed agent-edit, and the same command run again by its caller do not double or lose text"
#[test]
fn the_rerun_of_an_interrupted_edit_does_not_make_it_again() {
    // In the second case, the text to replace is gone once the edit is in.
    for new in ["mark+X", "done"] {
        let (dir, _daemon) = shared_mark();
        interrupted_edit(dir.path(), new);
        let text = format!("one {new} two\n");
        wait_for_note(dir.path(), &text);
        let (succeeded, said) = edit_mark(dir.path(), new);
        assert!(succeeded && said.contains(ALREADY), "{said}");
        assert_eq!(note(dir.path()), text);
        // The record is used up: the next one is a new edit.
        let (succeeded, said) = edit_mark(dir.path(), new);
        assert!(!said.contains(ALREADY), "{said}");
        assert_eq!(succeeded, new == "mark+X", "{said}");
    }
}

#[test]
fn a_caller_that_gives_up_on_a_hung_daemon_can_run_the_edit_again() {
    use nix::sys::signal::Signal::{SIGCONT, SIGSTOP};
    let (dir, daemon) = shared_mark();
    let held = Held::new(dir.path(), HeldAt::Sending);
    let mut edit = spawn_edit(dir.path(), "mark+X");
    held.wait();
    daemon.signal(SIGSTOP);
    held.go.send(true).expect("proxy");
    std::thread::sleep(Duration::from_millis(200));
    edit.kill().expect("give up");
    let _ = edit.wait();
    daemon.signal(SIGCONT);
    wait_for_note(dir.path(), "one mark+X two\n");
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(succeeded && said.contains(ALREADY), "{said}");
    assert_eq!(note(dir.path()), "one mark+X two\n");
}

#[test]
fn the_same_edit_run_twice_at_once_is_made_twice() {
    let (dir, _daemon) = shared_mark();
    let held = Held::new(dir.path(), HeldAt::Sending);
    let first = spawn_edit(dir.path(), "mark+X");
    held.wait();
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(succeeded && !said.contains(ALREADY), "{said}");
    held.go.send(true).expect("proxy");
    let (succeeded, said) = finish(first);
    assert!(succeeded, "{said}");
    wait_for_note(dir.path(), "one mark+X+X two\n");
}

#[test]
fn an_old_record_answers_nothing_and_is_removed() {
    let (dir, _daemon) = shared_mark();
    interrupted_edit(dir.path(), "mark+X");
    wait_for_note(dir.path(), "one mark+X two\n");
    let records = dir.path().join(".teamtypev/agent-edits");
    let two_hours_ago = std::time::SystemTime::now() - Duration::from_hours(2);
    for record in std::fs::read_dir(&records).expect("records") {
        std::fs::File::open(record.expect("record").path())
            .and_then(|file| file.set_modified(two_hours_ago))
            .expect("age the record");
    }
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(succeeded && !said.contains(ALREADY), "{said}");
    wait_for_note(dir.path(), "one mark+X+X two\n");
    assert_eq!(std::fs::read_dir(&records).expect("records").count(), 0);
}

#[test]
fn an_edit_whose_outcome_cannot_be_read_says_so_and_a_rerun_decides() {
    let (dir, daemon) = shared_mark();
    let held = Held::new(dir.path(), HeldAt::Applied);
    let edit = spawn_edit(dir.path(), "mark+X");
    held.wait();
    drop(daemon);
    // Another holds the store, and there is no daemon: nothing tells.
    let store = dir.path().join(teamtypev::sandbox::STORE_DIR);
    let lock = teamtypev::store::lock(dir.path(), &store).expect("lock");
    held.go.send(false).expect("proxy");
    let (succeeded, said) = finish(edit);
    assert!(!succeeded && said.contains("not known"), "{said}");
    drop(lock);
    let _daemon = Daemon::share(dir.path());
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(succeeded && said.contains(ALREADY), "{said}");
    wait_for_note(dir.path(), "one mark+X two\n");
}

#[test]
fn an_older_daemon_is_refused_with_nothing_changed() {
    let dir = tempfile::tempdir().expect("project");
    std::fs::create_dir(dir.path().join(".teamtypev")).expect("metadata");
    std::fs::write(dir.path().join("note.txt"), "one mark two\n").expect("file");
    let listener = UnixListener::bind(dir.path().join(".teamtypev/socket")).expect("socket");
    let old_daemon = std::thread::spawn(move || {
        let (mut socket, _) = listener.accept().expect("the command");
        let mut methods = vec![];
        for line in BufReader::new(socket.try_clone().expect("socket")).lines() {
            let message: serde_json::Value =
                serde_json::from_str(&line.expect("line")).expect("JSON");
            methods.push(message["method"].clone());
            let id = &message["id"];
            writeln!(
                socket,
                r#"{{"jsonrpc":"2.0","id":{id},"result":"success"}}"#
            )
            .expect("answer");
        }
        methods
    });
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(!succeeded && said.contains("too old"), "{said}");
    assert_eq!(old_daemon.join().expect("old daemon"), ["daemonWriter"]);
}

/// The first rerun takes the record; the second finds it locked, and counts as a new request, as
/// 2 runs of a command at the same time do.
#[test]
fn of_two_reruns_at_once_one_answers_for_the_interrupted_run() {
    let (dir, _daemon) = shared_mark();
    interrupted_edit(dir.path(), "mark+X");
    wait_for_note(dir.path(), "one mark+X two\n");
    let held = Held::new(dir.path(), HeldAt::Asking);
    let first = spawn_edit(dir.path(), "mark+X");
    held.wait();
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(succeeded && !said.contains(ALREADY), "{said}");
    held.go.send(true).expect("proxy");
    let (succeeded, said) = finish(first);
    assert!(succeeded && said.contains(ALREADY), "{said}");
    wait_for_note(dir.path(), "one mark+X+X two\n");
}

#[test]
fn a_rerun_that_the_daemon_has_forgotten_about_applies_nothing() {
    let (dir, daemon) = shared_mark();
    interrupted_edit(dir.path(), "mark+X");
    wait_for_note(dir.path(), "one mark+X two\n");
    drop(daemon);
    // A fresh start: the daemon that reads the file anew knows of no session.
    teamtypev::store::remove(dir.path()).expect("remove the store");
    let _daemon = Daemon::share(dir.path());
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(!succeeded && said.contains("not known"), "{said}");
    assert_eq!(note(dir.path()), "one mark+X two\n");
}

#[test]
fn an_edit_that_cannot_be_recorded_changes_nothing() {
    let (dir, _daemon) = shared_mark();
    successful(agent(dir.path(), &["agent-read", "--file", "note.txt"]));
    let metadata = dir.path().join(".teamtypev");
    let set_mode = |mode| {
        std::fs::set_permissions(&metadata, std::fs::Permissions::from_mode(mode))
            .expect("permissions");
    };
    set_mode(0o500);
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    set_mode(0o700);
    assert!(!succeeded && said.contains("could not record"), "{said}");
    assert_eq!(note(dir.path()), "one mark two\n");
}

#[test]
fn the_rerun_of_an_interrupted_restore_changes_nothing_more() {
    let (dir, _daemon) = shared_mark();
    let (succeeded, said) = edit_mark(dir.path(), "done");
    assert!(succeeded, "{said}");
    let list = successful(agent(dir.path(), &["history", "list", "note.txt"]));
    let before = (list.lines().count() - 1).to_string();
    let restore = ["history", "restore", "note.txt", "--yes", "--at", &before];
    let held = Held::new(dir.path(), HeldAt::Applied);
    let mut child = spawn(dir.path(), &restore);
    held.wait();
    child.kill().expect("kill the restore");
    let _ = child.wait();
    held.go.send(false).expect("proxy");
    wait_for_note(dir.path(), "one mark two\n");
    let said = successful(agent(dir.path(), &restore));
    assert!(said.contains("already holds that text"), "{said}");
    assert_eq!(note(dir.path()), "one mark two\n");
}

#[test]
fn a_rerun_while_the_daemon_hangs_says_that_it_does_not_know() {
    use nix::sys::signal::Signal::{SIGCONT, SIGSTOP};
    let (dir, daemon) = shared_mark();
    interrupted_edit(dir.path(), "mark+X");
    wait_for_note(dir.path(), "one mark+X two\n");
    daemon.signal(SIGSTOP);
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    daemon.signal(SIGCONT);
    assert!(
        !succeeded && said.contains("not known") && !said.contains("No edit was sent"),
        "{said}"
    );
    let (succeeded, said) = edit_mark(dir.path(), "mark+X");
    assert!(succeeded && said.contains(ALREADY), "{said}");
    assert_eq!(note(dir.path()), "one mark+X two\n");
}

#[test]
fn a_success_is_one_though_nobody_reads_standard_error() {
    let (dir, _daemon) = shared_mark();
    interrupted_edit(dir.path(), "mark+X");
    wait_for_note(dir.path(), "one mark+X two\n");
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    let status = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .arg("--directory")
        .arg(dir.path())
        .current_dir(dir.path())
        .env_remove("TEAMTYPEV_AGENT")
        .args(edit_args("mark", "mark+X"))
        .stderr(writer)
        .status()
        .expect("rerun");
    assert!(status.success(), "{status}");
    assert_eq!(note(dir.path()), "one mark+X two\n");
}

#[test]
fn a_rerun_of_an_edit_that_was_undone_says_so_and_the_next_makes_it() {
    let file = "one mark two\n";
    // An insertion, and a deletion, whose `new` is empty.
    for (old, new, undo) in [
        ("mark", "mark+X", ("mark+X", "mark")),
        ("mark ", "", ("one two", file.trim_end())),
    ] {
        let (dir, _daemon) = shared_mark();
        let args = edit_args(old, new);
        let edited = file.replace(old, new);
        interrupted(dir.path(), &args);
        wait_for_note(dir.path(), &edited);
        successful(agent(dir.path(), &edit_args(undo.0, undo.1)));
        let (succeeded, said) = finish(spawn(dir.path(), &args));
        assert!(!succeeded && said.contains("changed or undone"), "{said}");
        assert_eq!(note(dir.path()), file);
        successful(agent(dir.path(), &args));
        wait_for_note(dir.path(), &edited);
    }
}
