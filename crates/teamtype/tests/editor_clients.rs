// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! The messages of an editor plugin that is kept in another repository, sent through the real
//! `teamtypev client`, and the answers that it needs. A change of the editor protocol that fails
//! here breaks that plugin for everyone who has it.
//!
//! `editor_clients/obsidian-0.2.3.jsonl` holds what `SichangHe/teamtypev-obsidian` sends
//! (`src/session.ts`); `"other"` is a second editor. In what is expected, `"*"` stands for
//! anything and `"*text"` for a string that ends in `text`.

#![cfg(feature = "cli")]
#![expect(clippy::disallowed_methods, reason = "a test starts programs itself")]

use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

use serde_json::Value;

struct Editor {
    client: Child,
    input: ChildStdin,
    messages: mpsc::Receiver<Value>,
}

impl Editor {
    fn start(directory: &Path) -> Self {
        let mut client = Command::new(env!("CARGO_BIN_EXE_teamtypev"))
            .arg("client")
            .current_dir(directory)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("start the client");
        let input = client.stdin.take().expect("input");
        let mut output = BufReader::new(client.stdout.take().expect("output"));
        let (sender, messages) = mpsc::channel();
        std::thread::spawn(move || {
            loop {
                let mut header = String::new();
                let mut length = None;
                while header != "\r\n" {
                    if let Some(value) = header.strip_prefix("Content-Length: ") {
                        length = value.trim().parse::<usize>().ok();
                    }
                    header.clear();
                    if output.read_line(&mut header).expect("header") == 0 {
                        return;
                    }
                }
                let mut body = vec![0; length.expect("a length")];
                output.read_exact(&mut body).expect("body");
                let message = serde_json::from_slice(&body).expect("JSON");
                if sender.send(message).is_err() {
                    return;
                }
            }
        });
        Self {
            client,
            input,
            messages,
        }
    }

    fn send(&mut self, message: &Value) {
        let body = message.to_string();
        write!(self.input, "Content-Length: {}\r\n\r\n{body}", body.len()).expect("sent");
        self.input.flush().expect("sent");
    }

    fn expect(&self, expected: &Value) {
        let got = self
            .messages
            .recv_timeout(Duration::from_secs(10))
            .unwrap_or_else(|_| panic!("no message, but expected {expected}"));
        assert!(matches(expected, &got), "expected {expected}\ngot {got}");
    }
}

impl Drop for Editor {
    fn drop(&mut self) {
        let _ = self.client.kill();
        let _ = self.client.wait();
    }
}

fn matches(expected: &Value, got: &Value) -> bool {
    match (expected, got) {
        (Value::String(pattern), _) if pattern == "*" => true,
        (Value::String(pattern), Value::String(got)) => pattern
            .strip_prefix('*')
            .map_or(pattern == got, |end| got.ends_with(end)),
        (Value::Array(expected), Value::Array(got)) => {
            expected.len() == got.len() && expected.iter().zip(got).all(|(e, g)| matches(e, g))
        }
        (Value::Object(expected), Value::Object(got)) => {
            expected.len() == got.len()
                && expected
                    .iter()
                    .all(|(key, e)| got.get(key).is_some_and(|g| matches(e, g)))
        }
        _ => expected == got,
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn the_obsidian_plugin_is_answered_as_it_needs() {
    let dir = tempfile::tempdir().expect("project");
    let root = dir.path().canonicalize().expect("resolved");
    std::fs::create_dir(root.join(".teamtypev")).expect("metadata");
    std::fs::write(root.join("note.md"), "one 😀\ntwo\n").expect("note");
    let config = teamtypev::config::AppConfig {
        base_dir: root.clone(),
        username: Some("Ada".into()),
        ..teamtypev::config::AppConfig::default()
    };
    let document =
        teamtypev::daemon::DocumentActorHandle::new(&config, true, true).expect("starts");
    teamtypev::editor::spawn_socket_listener(&root.join(".teamtypev/socket"), document)
        .expect("editor listener");

    let steps = include_str!("editor_clients/obsidian-0.2.3.jsonl")
        .replace("$ROOT", root.to_str().expect("UTF-8 path"));
    tokio::task::spawn_blocking(move || {
        let mut obsidian = Editor::start(&root);
        let mut other = Editor::start(&root);
        for step in steps.lines() {
            let step: Value = serde_json::from_str(step).expect("a step");
            if let Some(name) = step["file"].as_str() {
                let text = std::fs::read_to_string(root.join(name)).expect("file");
                assert_eq!(Some(text.as_str()), step["is"].as_str());
                continue;
            }
            let editor = if step["editor"] == "obsidian" {
                &mut obsidian
            } else {
                &mut other
            };
            match step.get("send") {
                Some(message) => editor.send(message),
                None => editor.expect(&step["expect"]),
            }
        }
    })
    .await
    .expect("the editors finished");
}
