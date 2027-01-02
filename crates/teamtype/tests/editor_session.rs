// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! `teamtypev client --session` with a daemon, for an editor that brings unsaved texts back.

#![cfg(unix)]
#![expect(clippy::disallowed_methods, reason = "a test starts programs itself")]

use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdout, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn program(directory: &Path, args: &[&str]) -> Running {
    let child = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
        .args(args)
        .arg("--directory")
        .arg(directory)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("teamtypev");
    Running(child)
}

fn until(what: &str, mut is_so: impl FnMut() -> bool) {
    let end = Instant::now() + Duration::from_secs(20);
    while !is_so() {
        assert!(Instant::now() < end, "no {what}");
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn read_messages(stdout: ChildStdout) -> Receiver<Value> {
    let (got, messages) = channel();
    std::thread::spawn(move || {
        let mut stdout = BufReader::new(stdout);
        loop {
            let mut length = 0;
            let mut line = String::new();
            while line != "\r\n" {
                line.clear();
                if stdout.read_line(&mut line).unwrap_or(0) == 0 {
                    return;
                }
                if let Some(n) = line.strip_prefix("Content-Length: ") {
                    length = n.trim().parse().expect("a length");
                }
            }
            let mut body = vec![0; length];
            stdout.read_exact(&mut body).expect("a message");
            let _ = got.send(serde_json::from_slice(&body).expect("JSON"));
        }
    });
    messages
}

fn signal(program: &Running, signal: &str) {
    let sent = Command::new("kill")
        .args([signal, &program.0.id().to_string()])
        .status();
    assert!(sent.expect("kill").success());
}

struct Plugin {
    client: Running,
    messages: Receiver<Value>,
    seen: Vec<Value>,
}

impl Plugin {
    fn new(directory: &Path, resuming: Option<&[&str]>) -> Self {
        let mut client = program(directory, &["client", "--session"]);
        let messages = read_messages(client.0.stdout.take().expect("piped"));
        let mut plugin = Self {
            client,
            messages,
            seen: vec![],
        };
        // A process that has ended, as the editor of an earlier client.
        let mut ended = Command::new("true").spawn().expect("true");
        let pid = ended.id();
        ended.wait().expect("ended");
        plugin.send(&json!({"id": 1, "method": "hello",
            "params": {"pid": pid, "resuming": resuming}}));
        plugin
    }

    fn send(&mut self, message: &Value) {
        let body = message.to_string();
        let stdin = self.client.0.stdin.as_mut().expect("piped");
        write!(stdin, "Content-Length: {}\r\n\r\n{body}", body.len()).expect("sent");
    }

    fn wait(&mut self, method: &str) -> Value {
        loop {
            let message = self.messages.recv_timeout(Duration::from_secs(20));
            let message = message.unwrap_or_else(|_| panic!("no {method}: {:?}", self.seen));
            self.seen.push(message.clone());
            if message["method"] == method {
                return message["params"].clone();
            }
        }
    }

    /// The end of its input, as when the editor's window is reloaded.
    fn end(mut self) {
        drop(self.client.0.stdin.take());
        until("end of the client", || {
            self.client.0.try_wait().expect("waited").is_some()
        });
    }
}

#[test]
fn a_restored_text_is_neither_sent_again_nor_copied() {
    let directory = tempfile::tempdir().expect("directory");
    let base = directory.path().canonicalize().expect("canonical");
    let file = base.join("f");
    std::fs::create_dir(base.join(".teamtypev")).expect("made");
    std::fs::write(&file, "one\n").expect("written");
    let _daemon = program(&base, &["share", "--no-join-code"]);
    until("daemon", || base.join(".teamtypev/socket").exists());
    let uri = format!("file://{}", file.display());
    let read = || std::fs::read_to_string(&file).expect("read");
    let journal = |tab: &str| base.join(".teamtypev/tabs").join(tab);

    for (resuming, is_kept) in [(None, false), (Some(&[] as &[&str]), true)] {
        std::fs::write(&file, "one\n").expect("written");
        until("the file as the daemon has it", || read() == "one\n");
        let tab = if is_kept { "kept" } else { "gone" };
        let mut plugin = Plugin::new(&base, resuming);
        plugin
            .send(&json!({"method": "open", "params": {"tab": tab, "uri": uri, "text": "one\n"}}));
        plugin.wait("opened");
        plugin.send(&json!({"method": "change", "params": {"tab": tab, "text": "one\ntwo\n"}}));
        until("the line in the file", || read() == "one\ntwo\n");
        plugin.end();
        assert_eq!(journal(tab).exists(), is_kept);
    }

    // A backup from before the line was typed: it comes back to the tab as the daemon's change.
    let mut plugin = Plugin::new(&base, Some(&["kept"]));
    plugin.send(&json!({"method": "open",
        "params": {"tab": "new", "uri": uri, "text": "one\n", "restored": "kept"}}));
    plugin.wait("opened");
    let patch = plugin.wait("patch");
    assert_eq!(patch["delta"][0]["replacement"], "two\n", "{patch}");
    assert!(!journal("kept").exists());
    assert_eq!(read(), "one\ntwo\n");
    assert!(plugin.seen.iter().all(|m| m["method"] != "copied"));
    plugin.end();

    // A text that the tab never had is kept as a copy, and the shared one stays.
    let mut plugin = Plugin::new(&base, Some(&["new"]));
    plugin.send(&json!({"method": "open",
        "params": {"tab": "last", "uri": uri, "text": "other\n", "restored": "new"}}));
    let copied = plugin.wait("copied");
    let copy = copied["file"].as_str().expect("a file");
    assert_eq!(std::fs::read_to_string(copy).expect("the copy"), "other\n");
    plugin.wait("patch");
    assert_eq!(read(), "one\ntwo\n");
}

/// The next window's client cannot take a journal that this one holds.
#[test]
fn a_restoring_editor_s_client_ends_at_once_though_the_daemon_hangs() {
    let directory = tempfile::tempdir().expect("directory");
    let base = directory.path().canonicalize().expect("canonical");
    let file = base.join("f");
    std::fs::create_dir(base.join(".teamtypev")).expect("made");
    std::fs::write(&file, "one\n").expect("written");
    let daemon = program(&base, &["share", "--no-join-code"]);
    until("daemon", || base.join(".teamtypev/socket").exists());
    let uri = format!("file://{}", file.display());
    let mut plugin = Plugin::new(&base, Some(&[]));
    plugin.send(&json!({"method": "open", "params": {"tab": "t", "uri": uri, "text": "one\n"}}));
    plugin.wait("opened");
    signal(&daemon, "-STOP");
    plugin.send(&json!({"method": "change", "params": {"tab": "t", "text": "one\ntwo\n"}}));
    let ended = Instant::now();
    plugin.end();
    assert!(
        ended.elapsed() < Duration::from_secs(1),
        "{:?}",
        ended.elapsed()
    );
    assert!(base.join(".teamtypev/tabs/t").exists());
}

#[test]
fn what_was_typed_without_a_daemon_stays_in_the_tab_that_the_editor_brings_back() {
    let directory = tempfile::tempdir().expect("directory");
    let base = directory.path().canonicalize().expect("canonical");
    let file = base.join("f");
    std::fs::create_dir(base.join(".teamtypev")).expect("made");
    std::fs::write(&file, "one\n").expect("written");
    let uri = format!("file://{}", file.display());
    let mut plugin = Plugin::new(&base, Some(&[]));
    plugin.send(&json!({"method": "open", "params": {"tab": "t", "uri": uri, "text": "one\n"}}));
    plugin.send(&json!({"method": "change", "params": {"tab": "t", "text": "two\none\n"}}));
    plugin.wait("connected");
    std::thread::sleep(Duration::from_millis(500));
    plugin.end();
    let mut plugin = Plugin::new(&base, Some(&["t"]));
    plugin.send(&json!({"method": "open",
        "params": {"tab": "new", "uri": uri, "text": "two\none\n", "restored": "t"}}));
    std::thread::sleep(Duration::from_secs(1));
    let _daemon = program(&base, &["share", "--no-join-code"]);
    plugin.wait("opened");
    until("the text in the file", || {
        std::fs::read_to_string(&file).is_ok_and(|text| text == "two\none\n")
    });
    assert!(
        plugin.seen.iter().all(|m| m["method"] != "copied"),
        "{:?}",
        plugin.seen
    );
}

/// The buffer has more than the journal can be read to: nothing may be taken back from it.
#[test]
fn a_journal_with_an_unreadable_line_refuses_a_resume() {
    let directory = tempfile::tempdir().expect("directory");
    let base = directory.path().canonicalize().expect("canonical");
    let file = base.join("f");
    std::fs::create_dir(base.join(".teamtypev")).expect("made");
    std::fs::write(&file, "one\n").expect("written");
    let daemon = program(&base, &["share", "--no-join-code"]);
    until("daemon", || base.join(".teamtypev/socket").exists());
    let uri = format!("file://{}", file.display());
    let journal = base.join(".teamtypev/tabs/t");
    let n_records = |kind: &str| {
        let text = std::fs::read_to_string(&journal).unwrap_or_default();
        text.matches(&format!("{{\"{kind}\"")).count()
    };
    let mut plugin = Plugin::new(&base, Some(&[]));
    plugin.send(&json!({"method": "open", "params": {"tab": "t", "uri": uri, "text": "one\n"}}));
    plugin.wait("opened");
    let mut text = "one\n".to_string();
    let mut type_1 = |plugin: &mut Plugin| {
        text.push('x');
        plugin.send(&json!({"method": "change", "params": {"tab": "t", "text": text}}));
        text.clone()
    };
    for _ in 0..3 {
        let typed = type_1(&mut plugin);
        until("the letter in the file", || {
            std::fs::read_to_string(&file).expect("read") == typed
        });
    }
    drop(daemon);
    type_1(&mut plugin);
    let typed = type_1(&mut plugin);
    until("all typed in the journal", || n_records("Typed") == 5);
    drop(plugin);

    let mut lines: Vec<String> = std::fs::read_to_string(&journal)
        .expect("the journal")
        .lines()
        .map(str::to_string)
        .collect();
    let second = (lines.iter().enumerate())
        .filter(|(_, line)| line.starts_with("{\"Typed\""))
        .nth(1)
        .expect("5 of them")
        .0;
    lines.insert(second + 1, "damaged".into());
    std::fs::write(&journal, lines.join("\n") + "\n").expect("written");

    let _daemon = program(&base, &["share", "--no-join-code"]);
    let mut plugin = Plugin::new(&base, Some(&["t"]));
    plugin.send(
        &json!({"method": "open", "params": {"tab": "t", "uri": uri, "text": typed,
        "resume": {"turn": 5, "seen": 0}}}),
    );
    plugin.wait("stopped");
    assert!(plugin.seen.iter().all(|m| m["method"] != "patch"));
}
