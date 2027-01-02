// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! `teamtypev client --session` with a daemon, for an editor that brings unsaved texts back.

#![cfg(unix)]
#![expect(clippy::disallowed_methods, reason = "a test starts programs itself")]

use std::io::{BufRead, BufReader, Read, Write};
use std::net::Shutdown;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::process::{Child, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex};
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

/// The daemon's socket, through the test: it passes on so many more lines, then holds what comes.
#[derive(Clone, Default)]
struct Wire {
    lines_left: Arc<Mutex<usize>>,
    /// What was held on its way to the daemon, and on which connection.
    held: Arc<Mutex<Vec<(UnixStream, String)>>>,
    is_held: Arc<AtomicBool>,
    open: Arc<Mutex<Vec<UnixStream>>>,
}

impl Wire {
    fn pass_on(&self, from: UnixStream, mut to: UnixStream, to_daemon: bool) {
        let wire = self.clone();
        std::thread::spawn(move || {
            for line in BufReader::new(from).lines() {
                let Ok(line) = line else { break };
                let mut left = wire.lines_left.lock().expect("lines");
                let is_passed = *left > 0;
                *left = left.saturating_sub(1);
                drop(left);
                if !is_passed {
                    if to_daemon {
                        let to = to.try_clone().expect("socket");
                        wire.held.lock().expect("held").push((to, line));
                    }
                    wire.is_held.store(true, Ordering::SeqCst);
                } else if writeln!(to, "{line}").is_err() {
                    break;
                }
            }
        });
    }

    fn listen(&self, socket: &Path) {
        let daemon = socket.with_extension("daemon");
        std::fs::rename(socket, &daemon).expect("moved");
        let listener = UnixListener::bind(socket).expect("bound");
        let wire = self.clone();
        std::thread::spawn(move || {
            for program in listener.incoming() {
                let program = program.expect("accepted");
                let daemon = UnixStream::connect(&daemon).expect("daemon");
                let clone = |stream: &UnixStream| stream.try_clone().expect("socket");
                let both = [clone(&program), clone(&daemon)];
                wire.open.lock().expect("open").extend(both);
                wire.pass_on(clone(&program), clone(&daemon), true);
                wire.pass_on(daemon, program, false);
            }
        });
    }

    /// Ends the connections, which otherwise use up the open files.
    fn close(&self) {
        for stream in self.open.lock().expect("open").drain(..) {
            let _ = stream.shutdown(Shutdown::Both);
        }
    }
}

/// Runs `save`, which is killed once the wire holds after `n_lines` lines; whether it succeeded.
fn save_killed_after(base: &Path, file: &Path, wire: &Wire, n_lines: usize, input: &Value) -> bool {
    *wire.lines_left.lock().expect("lines") = n_lines;
    wire.is_held.store(false, Ordering::SeqCst);
    let mut save = program(base, &["save", file.to_str().expect("UTF-8")]);
    let body = input.to_string();
    let mut stdin = save.0.stdin.take().expect("piped");
    write!(stdin, "Content-Length: {}\r\n\r\n{body}", body.len()).expect("sent");
    let mut status = None;
    until("end of save", || {
        status = save.0.try_wait().expect("waited");
        status.is_some() || wire.is_held.load(Ordering::SeqCst)
    });
    let succeeded = status.is_some_and(|status| status.success());
    assert!(succeeded || wire.is_held.load(Ordering::SeqCst), "failed");
    succeeded
}

/// Killed at every step, twice in a row, then run to its end, with the same text or newer ones:
/// each typed character is in the file once, and what a killed run still had on its way changes
/// nothing when it arrives at last.
#[test]
fn a_save_may_be_run_again_after_any_kill() {
    let directory = tempfile::tempdir().expect("directory");
    let base = directory.path().canonicalize().expect("canonical");
    std::fs::create_dir(base.join(".teamtypev")).expect("made");
    let socket = base.join(".teamtypev/socket");
    let mut daemon = program(&base, &["share", "--no-join-code"]);
    // It logs each case, and would stop at a full pipe.
    let mut log = daemon.0.stdout.take().expect("piped");
    std::thread::spawn(move || std::io::copy(&mut log, &mut std::io::sink()));
    until("daemon", || socket.exists());
    let wire = Wire::default();
    wire.listen(&socket);
    let mut n_cases = 0;
    for changes in [false, true] {
        let texts = if changes {
            ["one\nabc\n", "one\nabcd\n", "one\nabcde\n"]
        } else {
            ["one\nabc\n"; 3]
        };
        for (first, second) in (0..).flat_map(|first| (0..14).map(move |second| (first, second))) {
            n_cases += 1;
            let file = base.join(format!("f{n_cases}"));
            std::fs::write(&file, "one\n").expect("written");
            let uri = format!("file://{}", file.display());
            let read = || std::fs::read_to_string(&file).expect("read");

            // The editor's connection, of which edit 1 arrived unanswered, and edit 2 not yet.
            let name = |what: &str| format!("{what}{n_cases}");
            let mut live = UnixStream::connect(socket.with_extension("daemon")).expect("daemon");
            live.set_read_timeout(Some(Duration::from_secs(20)))
                .expect("set");
            let mut answers = BufReader::new(live.try_clone().expect("socket")).lines();
            let open = json!({"jsonrpc": "2.0", "id": 1, "method": "open", "params": {"uri": uri,
                "content": "one\n", "daemonWrites": true, "session": name("live")}});
            let edit = |n: u64, at: usize, typed: &str| {
                let place = json!({"line": 1, "character": at});
                json!({"jsonrpc": "2.0", "id": n + 1, "method": "edit", "params": {"uri": uri,
                    "revision": 0, "session": name("live"), "n": n, "delta": [
                        {"range": {"start": place, "end": place}, "replacement": typed}]}})
            };
            for message in [open, edit(1, 0, "a")] {
                writeln!(live, "{message}").expect("sent");
                while !(answers.next().expect("open").expect("read"))
                    .contains(&format!("\"id\":{}", message["id"]))
                {}
            }
            until("the first edit", || read() == "one\na");

            let mut sent = vec![
                json!({"session": name("live"), "n": 1, "text": "one\na"}),
                json!({"session": name("live"), "n": 2, "text": "one\nab"}),
            ];
            let mut done = None;
            for (run, (n_lines, text)) in [first, second, usize::MAX].iter().zip(texts).enumerate()
            {
                let session = name(&format!("run{run}-"));
                let input = json!({"base": "one\n", "text": text, "session": session,
                    "sent": sent});
                if save_killed_after(&base, &file, &wire, *n_lines, &input) {
                    done = Some((run, text));
                    break;
                }
                sent.push(json!({"session": session, "n": 1, "text": text}));
            }
            let (run, text) = done.expect("the last run is not killed");
            // Only now arrives what was on its way.
            let _ = writeln!(live, "{}", edit(2, 1, "b"));
            for (mut to, line) in wire.held.lock().expect("held").drain(..) {
                let _ = writeln!(to, "{line}");
            }
            std::thread::sleep(Duration::from_millis(50));
            assert_eq!(read(), text, "killed after {first} and {second} lines");
            wire.close();
            if run == 0 {
                break;
            }
        }
    }
}

/// A `save` that has not opened its session when a later one asks about it may not do so any more,
/// whether the later one ran its own daemon or the daemon started anew after it.
#[test]
fn a_stalled_save_types_nothing_after_a_later_one() {
    for restarts in [false, true] {
        let directory = tempfile::tempdir().expect("directory");
        let base = directory.path().canonicalize().expect("canonical");
        let file = base.join("f");
        std::fs::create_dir(base.join(".teamtypev")).expect("made");
        std::fs::write(&file, "one\n").expect("written");
        let socket = base.join(".teamtypev/socket");
        let share = || {
            let mut daemon = program(&base, &["share", "--no-join-code"]);
            let mut log = daemon.0.stdout.take().expect("piped");
            std::thread::spawn(move || std::io::copy(&mut log, &mut std::io::sink()));
            until("daemon", || UnixStream::connect(&socket).is_ok());
            daemon
        };
        let stop = |mut daemon: Running| {
            signal(&daemon, "-INT");
            until("end of the daemon", || {
                daemon.0.try_wait().expect("waited").is_some()
            });
        };
        let save = |input: &Value| {
            let mut save = program(&base, &["save", file.to_str().expect("UTF-8")]);
            let body = input.to_string();
            let mut stdin = save.0.stdin.take().expect("piped");
            write!(stdin, "Content-Length: {}\r\n\r\n", body.len()).expect("sent");
            let (start, last) = body.split_at(body.len() - 1);
            write!(stdin, "{start}").expect("sent");
            (save, stdin, last.to_owned())
        };
        let end = |(mut save, mut stdin, last): (Running, std::process::ChildStdin, String)| {
            write!(stdin, "{last}").expect("sent");
            save.0.wait().expect("waited").success()
        };
        let daemon = share();
        stop(daemon);
        let first =
            save(&json!({"base": "one\n", "text": "one\nabc\n", "session": "first", "sent": []}));
        let sent = json!([{"session": "first", "n": 1, "text": "one\nabc\n"}]);
        let second = save(
            &json!({"base": "one\n", "text": "one\nabc\n", "session": "second", "sent": sent}),
        );
        assert!(end(second), "the later save");
        let daemon = restarts.then(share);
        assert!(!end(first), "the stalled save, restarts: {restarts}");
        let read = std::fs::read_to_string(&file).expect("read");
        assert_eq!(read, "one\nabc\n", "restarts: {restarts}");
        drop(daemon);
    }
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
