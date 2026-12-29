// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Stopping `teamtypev share` with a signal while an editor sends edits.

#![cfg(feature = "cli")]

use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::UnixStream;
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
