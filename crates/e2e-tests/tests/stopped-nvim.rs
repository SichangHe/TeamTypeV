// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! A real Neovim, with the plugin and a real `teamtypev client`, both stopped (SIGSTOP) while others
//! edit its file, against the daemon's real document actor and editor socket in this process.

#![expect(clippy::disallowed_methods, reason = "a test starts programs itself")]

use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::UnixStream;
use std::process::Command;
use std::time::Duration;

use e2e_tests::actors::{Actor, Neovim};
use serial_test::serial;
use teamtypev::config::AppConfig;
use teamtypev::daemon::DocumentActorHandle;
use teamtypev::document::Content;
use teamtypev::editor::spawn_socket_listener;

const N_EDITS: usize = 3000;
const TYPED: &str = "typed-after-the-stop";

/// Signals Neovim and the `teamtypev client` that it started, as `Ctrl+Z` in a terminal does. The
/// daemon drops the client that does not read.
fn signal(name: &str, pid: &str) {
    let sent = Command::new("kill").args([name, pid]).status();
    assert!(sent.expect("kill runs").success());
    let sent = Command::new("pkill").args([name, "-P", pid]).status();
    assert!(sent.expect("pkill runs").success(), "Neovim has no client");
}

/// Another editor adds `N_EDITS` lines at the top, each once the one before is answered. Returns
/// its connection.
fn edit_a_lot(socket: &std::path::Path, uri: &str) -> BufReader<UnixStream> {
    let mut editor = UnixStream::connect(socket).expect("connected");
    editor
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("timeout set");
    let mut answers = BufReader::new(editor.try_clone().expect("cloned"));
    let open = serde_json::json!({"jsonrpc":"2.0", "id":0, "method":"open", "params":{
        "uri": uri, "content":"end\n", "daemonWrites":true
    }});
    writeln!(editor, "{open}").expect("sent");
    for n in 0..=N_EDITS {
        // Cursors and Neovim's first edit come in between.
        let mut answer = String::new();
        while !answer.contains("success") {
            assert!(!answer.contains("error"), "before edit {n}: {answer}");
            answer.clear();
            let n_bytes = answers.read_line(&mut answer).expect("answered in time");
            assert!(n_bytes > 0, "disconnected before edit {n}");
        }
        if n == N_EDITS {
            break;
        }
        let edit = serde_json::json!({"jsonrpc":"2.0", "id":n + 1, "method":"edit", "params":{
            "uri": uri, "revision":0, "delta":[{"replacement":format!("line-{n}\n"), "range":{
                "start":{"line":0, "character":0}, "end":{"line":0, "character":0}
            }}]
        }});
        writeln!(editor, "{edit}").expect("sent");
    }
    answers
}

async fn typed_text_is_kept_once(max_waiting_bytes: Option<usize>) {
    let dir = tempfile::tempdir().expect("a directory");
    let base_dir = dir.path().canonicalize().expect("canonical");
    std::fs::create_dir(base_dir.join(".teamtypev")).expect("created");
    // The file that `DocumentActorHandle::content` shows.
    let file = base_dir.join("text");
    std::fs::write(&file, "end\n").expect("written");
    let config = AppConfig {
        base_dir: base_dir.clone(),
        max_waiting_bytes,
        ..AppConfig::default()
    };
    let document = DocumentActorHandle::new(&config, true, true).expect("starts");
    let socket = base_dir.join(".teamtypev/socket");
    spawn_socket_listener(&socket, document.clone()).expect("listens");

    let neovim = Neovim::new(Some(file.clone())).await;
    let pid = neovim.nvim.call_function("getpid", vec![]).await;
    let pid = pid.expect("a process ID").to_string();
    // Shared once an edit arrives in the file.
    neovim.nvim.command("normal Oopened").await.expect("typed");
    while !std::fs::read_to_string(&file).is_ok_and(|text| text.contains("opened")) {
        tokio::time::sleep(Duration::from_millis(20)).await;
    }

    signal("-STOP", &pid);
    let uri = format!("file://{}", file.display());
    let other = tokio::task::spawn_blocking(move || edit_a_lot(&socket, &uri));
    let mut other = other.await.expect("the other editor was served");
    signal("-CONT", &pid);
    let typed = format!("normal Go{TYPED}");
    neovim.nvim.command(&typed).await.expect("typed");

    let settled = async {
        loop {
            let buffer = neovim.content().await;
            let shared = document.content().await;
            let on_disk = std::fs::read_to_string(&file).expect("read");
            if buffer.contains(TYPED)
                && buffer.contains(&format!("line-{}\n", N_EDITS - 1))
                && buffer == on_disk
                && shared == Some(Content::String(buffer.clone()))
            {
                return buffer;
            }
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
    };
    let text = tokio::time::timeout(Duration::from_secs(60), settled).await;
    let text = text.expect("every copy agrees and has the typed text");
    let mut lines: Vec<&str> = text.lines().collect();
    lines.sort_unstable();
    let n_lines = lines.len();
    lines.dedup();
    assert_eq!(n_lines, lines.len(), "a line is there twice");
    assert_eq!(n_lines, N_EDITS + 3);

    let messages = neovim.nvim.command_output("messages").await;
    let messages = messages.expect("messages");
    assert_eq!(
        messages.contains("TeamTypeV offline"),
        max_waiting_bytes.is_some(),
        "{messages}"
    );
    // The other editor is told it once, too.
    let told = std::iter::from_fn(|| {
        let mut line = String::new();
        other.read_line(&mut line).ok().map(|_| line)
    })
    .take_while(|line| !line.is_empty());
    assert_eq!(told.filter(|line| line.contains(TYPED)).count(), 1);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
#[serial]
async fn text_typed_after_a_stop_is_kept_once() {
    typed_text_is_kept_once(None).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
#[serial]
async fn text_typed_after_a_stop_that_disconnected_is_kept_once() {
    typed_text_is_kept_once(Some(20_000)).await;
}
