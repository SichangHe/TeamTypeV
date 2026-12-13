// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Exhaustive check on the real `OTServer` that an agent edit and a concurrent editor edit are
//! both kept, in both arrival orders. This is the tested counterpart of
//! `verification/agent_keep/` (see its DESIGN.md): the proof covers any ops, assuming each edit
//! has at most one inserted run; this runs every pair of single-splice edits on every document of
//! up to 4 characters over {a, b, LF}, including overlapping and adjacent ranges.

use crate::ot::OTServer;
use crate::types::{EditorTextDelta, RevisionedEditorTextDelta, TextDelta};

/// Replace `del` characters at `at` by `ins`.
#[derive(Clone, Copy, Debug)]
struct Splice {
    at: usize,
    del: usize,
    ins: &'static str,
}

impl Splice {
    fn delta(self) -> TextDelta {
        let mut delta = TextDelta::default();
        delta.retain(self.at);
        delta.delete(self.del);
        delta.insert(self.ins);
        delta
    }

    /// The edit as an editor (or `agent-edit`) sends it: ranges in line/column and a replacement.
    fn editor_delta(self, doc: &str) -> EditorTextDelta {
        let mut delta = TextDelta::default();
        delta.retain(self.at);
        if self.del > 0 {
            delta.delete(self.del);
        } else {
            delta.insert(self.ins);
        }
        let mut op = EditorTextDelta::try_from_delta(delta, doc)
            .expect("the splice fits the document")
            .0
            .pop()
            .expect("one operation");
        op.replacement = self.ins.to_owned();
        EditorTextDelta(vec![op])
    }
}

fn splices(len: usize, inserts: &[&'static str]) -> Vec<Splice> {
    let mut all = vec![];
    for at in 0..=len {
        for del in 0..=len - at {
            for ins in inserts {
                if del > 0 || !ins.is_empty() {
                    all.push(Splice { at, del, ins });
                }
            }
        }
    }
    all
}

fn is_subsequence(needle: &[char], haystack: &[char]) -> bool {
    let mut rest = needle.iter().peekable();
    for c in haystack {
        if rest.peek() == Some(&c) {
            rest.next();
        }
    }
    rest.peek().is_none()
}

/// What `first` then `second` (both made against `doc`) must leave: both inserted runs, and every
/// character of `doc` that neither deleted, in order.
fn check_kept(doc: &str, agent: Splice, editor: Splice, result: &str, how: &str) {
    let untouched: Vec<char> = doc
        .chars()
        .enumerate()
        .filter(|(i, _)| {
            !(agent.at..agent.at + agent.del).contains(i)
                && !(editor.at..editor.at + editor.del).contains(i)
        })
        .map(|(_, c)| c)
        .collect();
    let context = format!("doc {doc:?}, agent {agent:?}, editor {editor:?}, {how}: {result:?}");
    assert!(result.contains(agent.ins), "agent text lost: {context}");
    assert!(result.contains(editor.ins), "editor text lost: {context}");
    let result_chars: Vec<char> = result.chars().collect();
    assert!(
        is_subsequence(&untouched, &result_chars),
        "text outside both edits lost: {context}"
    );
}

#[test]
fn agent_edit_and_concurrent_editor_edit_are_both_kept_in_every_order() {
    let mut docs = vec![String::new()];
    for _ in 0..4 {
        let longer: Vec<String> = docs
            .iter()
            .flat_map(|d| ['a', 'b', '\n'].map(|c| format!("{d}{c}")))
            .collect();
        docs.extend(longer);
        docs.sort();
        docs.dedup();
    }
    let mut cases = 0_usize;
    for doc in &docs {
        let len = doc.chars().count();
        for agent in splices(len, &["", "X", "Y\nZ"]) {
            for editor in splices(len, &["", "P", "Q\nR"]) {
                // The editor's edit reaches the daemon first: the agent's connection learns it as
                // a daemon change, then receives the agent's edit made against the old revision.
                let mut server = OTServer::new(doc.clone());
                server.apply_crdt_change(&editor.delta()).unwrap();
                server
                    .apply_editor_operation(RevisionedEditorTextDelta::new(
                        0,
                        agent.editor_delta(doc),
                    ))
                    .unwrap();
                check_kept(doc, agent, editor, server.current_content(), "editor first");

                // The agent's edit is first: the editor's connection learns it as a daemon change
                // and then receives the editor's edit made against the old revision.
                let mut server = OTServer::new(doc.clone());
                server.apply_crdt_change(&agent.delta()).unwrap();
                server
                    .apply_editor_operation(RevisionedEditorTextDelta::new(
                        0,
                        editor.editor_delta(doc),
                    ))
                    .unwrap();
                check_kept(doc, agent, editor, server.current_content(), "agent first");
                cases += 1;
            }
        }
    }
    assert!(cases > 100_000, "only {cases} cases ran");
}
