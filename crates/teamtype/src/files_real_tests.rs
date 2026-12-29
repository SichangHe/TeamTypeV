// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Real programs save a file hundreds of times while a peer types into it, on the real clock:
//! `cargo test -- --ignored real_programs --nocapture`. Takes about 15 minutes. `REAL_PROGRAM` picks
//! one, `REAL_SAVES` how often it saves, `EMACS` names the Emacs to use.
//!
//! What must hold: each line that a program added is there once, each old line is there once, and so
//! is each line of the peer; but a program that has read the file before a line of the peer came,
//! and writes it whole afterwards, takes that line away (`docs/file-store.md`). Those are counted.

use std::collections::HashMap;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use rand::{RngExt, SeedableRng, rngs::StdRng};

use crate::document::{Content, Document};
use crate::files::Files;
use crate::path::RelativePath;

/// The name, and a shell command that adds the line `$line` to the file `f`, or fails: Vim refuses to
/// write a file that changed since it was read, and does not say so in its exit code.
const PROGRAMS: [(&str, &str); 9] = [
    (
        "vim",
        r#"vim -es -u NONE -N -i NONE -c "call append('$', '$line')" -c 'w!' -c 'if !&modified | call writefile([], "../b/ok") | endif' -c 'qa!' f; rm ../b/ok"#,
    ),
    (
        "vim with a backup, renaming",
        r#"vim -es -u NONE -N -i NONE --cmd 'set backup backupcopy=no backupdir=.. backupskip=' -c "call append('$', '$line')" -c 'w!' -c 'if !&modified | call writefile([], "../b/ok") | endif' -c 'qa!' f; rm ../b/ok"#,
    ),
    (
        "nvim",
        r#"nvim --headless --clean -c "call append('$', '$line')" -c 'w!' -c 'if !&modified | call writefile([], "../b/ok") | endif' -c 'qa!' f; rm ../b/ok"#,
    ),
    (
        "nvim with a backup, renaming",
        r#"nvim --headless --clean --cmd 'set backup backupcopy=no backupdir=.. backupskip=' -c "call append('$', '$line')" -c 'w!' -c 'if !&modified | call writefile([], "../b/ok") | endif' -c 'qa!' f; rm ../b/ok"#,
    ),
    (
        "emacs",
        r#"${EMACS:-emacs} -Q --batch f --eval "(progn (setq backup-directory-alist '((\".\" . \"../b\"))) (goto-char (point-max)) (insert \"$line\n\") (set-visited-file-modtime) (save-buffer))""#,
    ),
    ("sed -i", r#"sed -i "\$a $line" f"#),
    (
        "git apply",
        r#"n=$(wc -l < f); printf -- '--- a/f\n+++ b/f\n@@ -%s,0 +%s @@\n+%s\n' "$n" "$((n + 1))" "$line" | git apply --unidiff-zero"#,
    ),
    (
        "shell that writes the file",
        r#"new=$(cat f; echo "$line"); printf '%s\n' "$new" > f"#,
    ),
    ("shell that appends", r#"echo "$line" >> f"#),
];

#[test]
#[ignore = "takes minutes, and needs the programs"]
fn real_programs() {
    let only = std::env::var("REAL_PROGRAM").ok();
    let n_saves = std::env::var("REAL_SAVES").map_or(300, |n| n.parse().expect("a number"));
    for (name, command) in PROGRAMS {
        if only.as_ref().is_none_or(|only| only == name) {
            run(name, command, n_saves);
        }
    }
    if only.is_none() {
        // One that keeps the file open for all of its lines.
        let lines = "for n in $(seq 0 299); do echo \"program $n.\"; sleep 0.01; done >> f";
        run("shell that keeps it open", lines, 0);
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "other people's programs, in a folder of the test"
)]
fn shell(command: &str, line: &str, dir: &Path) -> bool {
    Command::new("sh")
        .args(["-c", command])
        .env("line", line)
        .env("HOME", dir)
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .expect("a shell")
        .success()
}

/// `n_saves` is 0 for a program that adds 300 lines on its own.
fn run(name: &str, command: &'static str, n_saves: usize) {
    let root = tempfile::tempdir().expect("a folder");
    let dir = root.path().join("s");
    std::fs::create_dir(&dir).expect("a folder");
    std::fs::create_dir(root.path().join("b")).expect("a folder");
    let old: Vec<String> = (0..200).map(|n| format!("old {n}.\n")).collect();
    let old = old.concat();
    std::fs::write(dir.join("f"), &old).expect("written");
    let path = RelativePath::new("f");
    let (mut files, _) = Files::open(&dir, Instant::now()).expect("opens");
    let mut doc = Document::default();
    let mut reconcile = |doc: &mut Document| {
        let paths = [path.clone()];
        files
            .reconcile(doc, Instant::now(), paths, false)
            .expect("works");
        let base = files.base(&path).cloned().unwrap_or_default();
        String::from_utf8(base).expect("text")
    };
    reconcile(&mut doc);
    std::thread::sleep(crate::files::QUIET);
    reconcile(&mut doc);
    // When each save began and ended, and the lines saved.
    let saves = Arc::new(Mutex::new((vec![], vec![])));
    let (log, program_dir) = (Arc::clone(&saves), dir.clone());
    let program = std::thread::spawn(move || {
        for n in 0..n_saves.max(1) {
            let (line, start) = (format!("program {n}."), Instant::now());
            let works = shell(command, &line, &program_dir);
            let mut log = log.lock().expect("no panic");
            log.0.push((start, Instant::now()));
            if n_saves == 0 {
                log.1.extend((0..300).map(|n| format!("program {n}.")));
            } else if works {
                log.1.push(line);
            }
            drop(log);
            // Now and then for long enough that the daemon writes the file in between.
            std::thread::sleep(Duration::from_millis([5, 230, 290, 410][n * 7 % 4]));
        }
    });
    let mut rng = StdRng::seed_from_u64(1);
    let text = |doc: &Document| match doc.current_file_content(&path) {
        Some(Content::String(text)) => text.clone(),
        other => panic!("{name}: {other:?}"),
    };
    // The lines of the peer, and between which times each came on the disk.
    let (mut typed, mut on_disk) = (vec![], HashMap::new());
    let mut next = Instant::now();
    while !program.is_finished() {
        if next <= Instant::now() {
            next = Instant::now() + Duration::from_millis(rng.random_range(5..40));
            let line = format!("peer {}.", typed.len());
            let now = text(&doc);
            let lines: Vec<&str> = now.split_inclusive('\n').collect();
            let (before, after) = lines.split_at(rng.random_range(0..=lines.len()));
            let new = format!("{}{line}\n{}", before.concat(), after.concat());
            doc.update_text(&new, &path);
            typed.push(line);
        }
        let before = Instant::now();
        for line in reconcile(&mut doc).lines() {
            if line.starts_with("peer") && !on_disk.contains_key(line) {
                on_disk.insert(line.to_string(), (before, Instant::now()));
            }
        }
        std::thread::sleep(Duration::from_millis(3));
    }
    program.join().expect("no panic");
    for _ in 0..5 {
        std::thread::sleep(crate::files::QUIET);
        reconcile(&mut doc);
    }
    let text = text(&doc);
    assert_eq!(
        std::fs::read_to_string(dir.join("f")).ok(),
        Some(text.clone()),
        "{name}"
    );
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for line in text.lines() {
        *counts.entry(line).or_default() += 1;
    }
    let saves = std::mem::take(&mut *saves.lock().expect("no panic"));
    let count = |line: &str| counts.get(line).copied().unwrap_or(0);
    // It came on the disk between these two times: may a program have been at work then?
    let is_in_a_save = |line: &str| {
        on_disk.get(line).is_some_and(|(from, to)| {
            let mut saves = saves.0.iter();
            saves.any(|(start, end)| start <= to && from <= end)
        })
    };
    let doubled: Vec<_> = counts.iter().filter(|(_, n)| **n > 1).collect();
    let lost: Vec<_> = old
        .lines()
        .chain(saves.1.iter().map(String::as_str))
        .filter(|line| count(line) == 0)
        .collect();
    let taken: Vec<_> = typed.iter().filter(|line| count(line) == 0).collect();
    let unexplained: Vec<_> = taken.iter().filter(|line| !is_in_a_save(line)).collect();
    println!(
        "{name}: {} lines saved, {} typed by the peer: {} doubled, {} lost, {} of the peer taken away by a program that had read the file before",
        saves.1.len(),
        typed.len(),
        doubled.len(),
        lost.len() + unexplained.len(),
        taken.len() - unexplained.len(),
    );
    assert!(doubled.is_empty(), "{name}: {doubled:?}");
    assert!(lost.is_empty(), "{name}: {lost:?}");
    assert!(unexplained.is_empty(), "{name}: {unexplained:?}");
    assert!(saves.1.len() * 10 >= n_saves.max(1) * 8, "{name} works");
}
