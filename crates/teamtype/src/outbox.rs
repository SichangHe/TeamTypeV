// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! What waits for each receiver: 🤖 one ordered queue per editor and per peer, owned and filled by
//! the document actor, which never waits for a receiver. Free of IO.
//!
//! - an editor: its task in `editor.rs` takes the batches and writes them to the socket
//! - a peer: its `SyncActor` asks whenever it can send. The text it lacks follows from the document
//!   and its sync state, so only cursors are kept here

use std::collections::HashMap;
use std::mem;

use tokio::sync::{mpsc, oneshot};

use crate::editor_protocol::{EditorProtocolMessageToEditor, OutgoingMessage};
use crate::types::{CursorId, EphemeralMessage};

/// How many batches may wait for an editor that does not read. Each holds what one event made for
/// it; the socket's own buffer comes on top.
pub const MAX_UNREAD_BATCHES: usize = 1024;

/// Messages for one editor, in the order in which the document actor made them.
///
/// Dropping it disconnects the editor once it has read everything handed over: an editor that
/// lacked the answer to an edit the document has would send that edit again when it reconnects.
pub struct EditorOutbox {
    /// Not handed over yet: made by the event being handled, or waiting for a save.
    waiting: Vec<OutgoingMessage>,
    /// `waiting` answers a change that the saved document may lack.
    needs_save: bool,
    unread: mpsc::Sender<Vec<OutgoingMessage>>,
}

impl EditorOutbox {
    pub fn new(max_unread_batches: usize) -> (Self, mpsc::Receiver<Vec<OutgoingMessage>>) {
        let (unread, batches) = mpsc::channel(max_unread_batches);
        let outbox = Self {
            waiting: vec![],
            needs_save: false,
            unread,
        };
        (outbox, batches)
    }

    /// Queues `message`. A cursor replaces the one of the same person that still waits here.
    pub fn put(&mut self, message: OutgoingMessage) {
        if let Some(person) = cursor_owner(&message) {
            self.waiting
                .retain(|earlier| cursor_owner(earlier) != Some(person));
        }
        self.waiting.push(message);
    }

    /// Holds back what waits, and all that follows it, until the document is saved.
    pub fn hold_until_saved(&mut self) {
        self.needs_save = true;
    }

    pub fn needs_save(&self) -> bool {
        self.needs_save
    }

    /// Passes `message` on ahead of what waits for a save. It must not tell the editor anything
    /// about its edits.
    pub fn overtake(&mut self, message: OutgoingMessage) {
        // The last place stays free for the answers that wait: `hand_over` never loses any.
        if self.unread.capacity() > 1 {
            let _ = self.unread.try_send(vec![message]);
        } else {
            self.put(message);
        }
    }

    /// Hands over what waits, unless it needs a save and the document is not `saved`. Whether the
    /// editor stays connected: not when it is gone, or when this took the last place.
    #[must_use]
    pub fn hand_over(&mut self, saved: bool) -> bool {
        if self.waiting.is_empty() || (self.needs_save && !saved) {
            return true;
        }
        self.needs_save = false;
        self.unread.try_send(mem::take(&mut self.waiting)).is_ok() && self.unread.capacity() > 0
    }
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
