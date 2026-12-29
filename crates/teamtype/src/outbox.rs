// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! What waits for each receiver: 🤖 one ordered queue per editor and per peer, owned and filled by
//! the document actor, which never waits for a receiver. Free of IO.
//!
//! A receiver asks for more whenever it can send: an editor's writer task (`editor.rs`), a peer's
//! `SyncActor`. The text that a peer lacks follows from the document and its sync state, so only
//! cursors are kept for it here.

use std::collections::HashMap;
use std::mem;

use tokio::sync::oneshot;

use crate::editor_protocol::{EditorProtocolMessageToEditor, OutgoingMessage};
use crate::files::Saved;
use crate::types::{CursorId, EphemeralMessage};

/// About how many bytes may wait for an editor that does not read before it is disconnected. As
/// many again can be on their way in its writer task. Many hours of ordinary editing: a
/// disconnect is the last resort.
pub const MAX_WAITING_BYTES: usize = 64 << 20;

/// Messages for one editor, in the order in which the document actor made them.
#[derive(Default)]
pub struct EditorOutbox {
    waiting: Vec<OutgoingMessage>,
    /// Answers that say nothing about the document or the editor's edits.
    at_once: Vec<OutgoingMessage>,
    waiting_bytes: usize,
    /// The writer can send.
    asked: Option<oneshot::Sender<Vec<OutgoingMessage>>>,
}

impl EditorOutbox {
    /// Queues `message`. A cursor replaces the one of the same person that still waits. Costs a
    /// walk over what waits, for a cursor.
    pub fn put(&mut self, message: OutgoingMessage) {
        if let Some(person) = cursor_owner(&message)
            && let Some(earlier) = self
                .waiting
                .iter()
                .position(|earlier| cursor_owner(earlier) == Some(person))
        {
            self.waiting_bytes -= size_bytes(&self.waiting.remove(earlier));
        }
        self.waiting_bytes += size_bytes(&message);
        self.waiting.push(message);
    }

    /// The editor sent an edit of its own: it ignores every edit of this file that says a smaller
    /// revision, and gets each of them anew. With a long queue and many edits that come at once, as after
    /// a reconnect, sending all would be the product of both.
    pub fn drop_outdated(&mut self, file: &str, before: usize) {
        self.waiting.retain(|message| {
            !matches!(
                message,
                OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit { uri, revision, .. })
                    if uri == file && *revision < before
            )
        });
        self.waiting_bytes = self.all_waiting_bytes();
    }

    fn all_waiting_bytes(&self) -> usize {
        self.waiting
            .iter()
            .chain(&self.at_once)
            .map(size_bytes)
            .sum()
    }

    /// Queues `message` for sending also while the document cannot be saved. It must not tell the
    /// editor anything about its edits.
    pub fn put_at_once(&mut self, message: OutgoingMessage) {
        self.waiting_bytes += size_bytes(&message);
        self.at_once.push(message);
    }

    pub fn ask(&mut self, writer: oneshot::Sender<Vec<OutgoingMessage>>) {
        self.asked = Some(writer);
    }

    /// Whether the writer asked, and there is something for it.
    pub const fn has_taker(&self) -> bool {
        self.asked.is_some() && !(self.waiting.is_empty() && self.at_once.is_empty())
    }

    /// Whether an edit waits, which the editor's next one can outdate.
    pub fn has_edit(&self) -> bool {
        let is_edit = |message: &OutgoingMessage| {
            matches!(
                message,
                OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit { .. })
            )
        };
        self.waiting.iter().any(is_edit)
    }

    /// Gives the writer, if it asked, what waits; only what goes at once while the document cannot
    /// be saved.
    pub fn hand_over(&mut self, saved: Option<&Saved<'_>>) {
        if self.at_once.is_empty() && (self.waiting.is_empty() || saved.is_none()) {
            return;
        }
        let Some(writer) = self.asked.take() else {
            return;
        };
        let mut batch = mem::take(&mut self.at_once);
        if saved.is_some() {
            batch.append(&mut self.waiting);
        }
        self.waiting_bytes = self.all_waiting_bytes();
        // A writer that is gone reports nothing: the editor's connection is broken.
        let _ = writer.send(batch);
    }

    /// Whether the editor's socket has taken everything: nothing waits, and the writer, which asks
    /// once it has written a batch, asks for more.
    pub fn is_written(&self) -> bool {
        self.waiting.is_empty() && self.at_once.is_empty() && self.asked.is_some()
    }

    /// Whether more than `max_bytes` wait while the editor does not take them. One that would take
    /// them is not to blame: they wait for a save, and the document holds the same changes.
    pub fn is_stuck(&self, max_bytes: usize) -> bool {
        self.asked.is_none() && self.waiting_bytes > max_bytes
    }
}

/// About how much memory `message` takes.
fn size_bytes(message: &OutgoingMessage) -> usize {
    let text_bytes = match message {
        OutgoingMessage::Notification(EditorProtocolMessageToEditor::Edit {
            uri, delta, ..
        }) => {
            let texts = delta
                .0
                .iter()
                .map(|op| size_of_val(op) + op.replacement.len());
            uri.len() + texts.sum::<usize>()
        }
        OutgoingMessage::Notification(EditorProtocolMessageToEditor::Cursor {
            uri,
            ranges,
            ..
        }) => uri.len() + size_of_val(ranges.as_slice()),
        OutgoingMessage::Response(_) => 0,
    };
    size_of_val(message) + text_bytes
}

fn cursor_owner(message: &OutgoingMessage) -> Option<&CursorId> {
    match message {
        OutgoingMessage::Notification(EditorProtocolMessageToEditor::Cursor { userid, .. }) => {
            Some(userid)
        }
        _ => None,
    }
}

/// The newest cursor of each person that one peer has not been given yet.
pub struct PeerOutbox {
    /// Closed once the peer's `SyncActor` is gone, however it ended.
    receiver: oneshot::Sender<()>,
    cursors: HashMap<CursorId, EphemeralMessage>,
}

impl PeerOutbox {
    /// The peer is connected for as long as the returned value lives.
    pub fn new() -> (Self, oneshot::Receiver<()>) {
        let (receiver, alive) = oneshot::channel();
        let outbox = Self {
            receiver,
            cursors: HashMap::new(),
        };
        (outbox, alive)
    }

    pub fn is_connected(&self) -> bool {
        !self.receiver.is_closed()
    }

    pub fn put(&mut self, cursor: EphemeralMessage) {
        self.cursors.insert(cursor.cursor_id.clone(), cursor);
    }

    pub fn is_empty(&self) -> bool {
        self.cursors.is_empty()
    }

    pub fn take(&mut self) -> Vec<EphemeralMessage> {
        mem::take(&mut self.cursors).into_values().collect()
    }
}
