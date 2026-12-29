// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Stopping the daemon while an editor sends edits.

#![cfg(feature = "cli")]
#![expect(clippy::disallowed_methods, reason = "a test starts programs itself")]

use std::io::{BufRead, BufReader, Read, Write};
use std::net::Shutdown;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use nix::sys::signal::{Signal, kill};
use nix::unistd::Pid;
use teamtypev::document::Content;
use teamtypev::path::RelativePath;

/// Between the line that says that sharing began and the signal handlers being in place.
const HANDLERS_READY: Duration = Duration::from_secs(2);

struct Share(Child);

impl Share {
    fn start(directory: &Path, shell_setup: &str) -> Self {
        std::fs::create_dir_all(directory.join(".teamtypev")).expect("metadata directory");
        let mut child = Command::new("sh")
            .args([
                "-c",
                &format!("{shell_setup} exec \"$@\""),
                "teamtypev-test",
            ])
            .arg(env!("CARGO_BIN_EXE_teamtypev"))
            .args(["share", "--no-join-code", "--directory"])
            .arg(directory)
            .env("HOME", directory)
            .env_remove("RUST_LOG")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("start share");
        // Closed after this, so that later log lines fail, as they do once a terminal is gone.
        let output = BufReader::new(child.stdout.take().expect("output"));
        let share = Self(child);
        assert!(
            output
                .lines()
                .any(|line| line.expect("output line").contains("Sharing '")),
            "share ended early"
        );
        share
    }

    fn signal(&self, signal: Signal) {
        kill(Pid::from_raw(self.0.id() as i32), signal).expect("send signal");
    }

    fn wait(&mut self) -> ExitStatus {
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            if let Some(status) = self.0.try_wait().expect("share status") {
                return status;
            }
            assert!(Instant::now() < deadline, "share did not stop");
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

impl Drop for Share {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// Types one letter at a time until the daemon stops; returns how many were answered and saved.
fn type_until_stopped(signal: Signal, typing_time: Duration) -> (usize, usize) {
    let directory = tempfile::tempdir().expect("project");
    let file = directory.path().join("note.txt");
    std::fs::write(&file, "").expect("note");
    let mut share = Share::start(directory.path(), "");
    let mut socket =
        UnixStream::connect(directory.path().join(".teamtypev/socket")).expect("socket");
    let mut answers = BufReader::new(socket.try_clone().expect("socket copy")).lines();
    let mut request = |id: usize, method: &str, params: &str| -> bool {
        let uri = format!("file://{}", file.display());
        let sent = writeln!(
            socket,
            r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":{{"uri":"{uri}",{params}}}}}"#
        );
        sent.is_ok()
            && answers.by_ref().map_while(Result::ok).any(|line| {
                assert!(!line.contains("\"error\""), "{line}");
                line.contains("\"result\"") && line.contains(&format!("\"id\":{id}"))
            })
    };
    assert!(request(0, "open", r#""content":"","daemonWrites":true"#));
    let process = Pid::from_raw(share.0.id() as i32);
    let stopper = std::thread::spawn(move || {
        std::thread::sleep(HANDLERS_READY + typing_time);
        kill(process, signal).expect("send signal");
    });
    let position = r#"{"line":0,"character":0}"#;
    let edit = format!(
        r#""revision":0,"delta":[{{"range":{{"start":{position},"end":{position}}},"replacement":"x"}}]"#
    );
    let mut answered = 0;
    while request(answered + 1, "edit", &edit) {
        answered += 1;
    }
    stopper.join().expect("stopper");
    let status = share.wait();
    assert!(
        status.success(),
        "{signal} did not stop share cleanly: {status}"
    );
    let document = teamtypev::history::load(directory.path()).expect("saved history");
    let saved = match document.current_file_content(&RelativePath::new("note.txt")) {
        Some(Content::String(text)) => text.len(),
        _ => 0,
    };
    (answered, saved)
}

/// An editor sends an edit again that was saved but not answered, which doubles its text.
#[test]
fn every_saved_edit_is_answered_before_a_signal_stops_the_daemon() {
    // With SIGKILL, which cannot be handled, 2 of 12 stops leave one unanswered.
    std::thread::scope(|scope| {
        for signal in [Signal::SIGHUP, Signal::SIGTERM, Signal::SIGINT] {
            scope.spawn(move || {
                for i in 0..4 {
                    let typing_time = Duration::from_millis(37 * i);
                    let (answered, saved) = type_until_stopped(signal, typing_time);
                    assert!(answered > 0);
                    assert_eq!(answered, saved, "{signal}");
                }
            });
        }
    });
}

/// The answers wait in the daemon by then: far more than the socket holds. An editor that reads
/// nothing at all does not keep the daemon from stopping.
#[test]
fn an_editor_that_reads_slowly_still_gets_every_answer() {
    const N_EDITS: usize = 3000;
    for reads in [true, false] {
        let directory = tempfile::tempdir().expect("project");
        let file = directory.path().join("note.txt");
        std::fs::write(&file, "").expect("note");
        let mut share = Share::start(directory.path(), "");
        std::thread::sleep(HANDLERS_READY);
        let mut socket =
            UnixStream::connect(directory.path().join(".teamtypev/socket")).expect("socket");
        let mut requests = vec![format!(
            r#""method":"open","params":{{"uri":"file://{}","content":"","daemonWrites":true}}"#,
            file.display()
        )];
        requests.resize(
            1 + N_EDITS,
            format!(
                r#""method":"edit","params":{{"uri":"file://{}","revision":0,"delta":[{{"range":{{"start":{{"line":0,"character":0}},"end":{{"line":0,"character":0}}}},"replacement":"x"}}]}}"#,
                file.display()
            ),
        );
        let answers = socket.try_clone().expect("socket copy");
        let typing = std::thread::spawn(move || {
            for (id, request) in requests.iter().enumerate() {
                if writeln!(socket, r#"{{"jsonrpc":"2.0","id":{id},{request}}}"#).is_err() {
                    break;
                }
            }
        });
        // In the middle of the edits, or after them.
        while std::fs::read_to_string(&file).expect("note").len() < N_EDITS / 2 {
            std::thread::sleep(Duration::from_millis(5));
        }
        share.signal(Signal::SIGTERM);
        let mut answered = 0;
        if reads {
            for line in BufReader::new(answers).lines().map_while(Result::ok) {
                assert!(!line.contains("\"error\""), "{line}");
                answered += usize::from(line.contains("\"result\""));
                if answered < 100 {
                    std::thread::sleep(Duration::from_millis(5));
                }
            }
        }
        assert!(share.wait().success());
        typing.join().expect("typing");
        let document = teamtypev::history::load(directory.path()).expect("saved history");
        let Some(Content::String(text)) =
            document.current_file_content(&RelativePath::new("note.txt"))
        else {
            panic!("no text")
        };
        assert!(text.len() >= N_EDITS / 2);
        if reads {
            assert_eq!(answered, 1 + text.len());
        }
    }
}

#[test]
fn a_share_started_with_nohup_outlives_its_terminal() {
    let directory = tempfile::tempdir().expect("project");
    let mut share = Share::start(directory.path(), "trap '' HUP;");
    std::thread::sleep(HANDLERS_READY);
    share.signal(Signal::SIGHUP);
    std::thread::sleep(Duration::from_secs(1));
    assert!(
        share.0.try_wait().expect("share status").is_none(),
        "stopped"
    );
    share.signal(Signal::SIGTERM);
    assert!(share.wait().success());
}

/// The daemon takes no more, so the client's next write fails, and then sends its last answer.
#[test]
fn the_client_passes_on_the_last_answer_of_a_daemon_that_stops() {
    let directory = tempfile::tempdir().expect("project");
    std::fs::create_dir(directory.path().join(".teamtypev")).expect("metadata directory");
    let daemon =
        UnixListener::bind(directory.path().join(".teamtypev/socket")).expect("daemon socket");
    let mut client = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .args(["client", "--directory"])
        .arg(directory.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start client");
    let mut editor = client.stdin.take().expect("client input");
    let (mut connection, _) = daemon.accept().expect("client connects");
    write!(editor, "Content-Length: 5\r\n\r\nfirst").expect("first message");
    let mut line = [0; 6];
    connection
        .read_exact(&mut line)
        .expect("first message arrives");
    connection.shutdown(Shutdown::Read).expect("take no more");
    write!(editor, "Content-Length: 6\r\n\r\nsecond").expect("second message");
    std::thread::sleep(Duration::from_millis(500));
    // Fails if the client is gone, which the check below reports.
    let _ = connection.write_all(b"answer\n");
    drop(connection);
    let output = client.wait_with_output().expect("client ends");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "Content-Length: 6\r\n\r\nanswer"
    );
}
