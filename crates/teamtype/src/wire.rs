// SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! What peers send each other. Free of IO, so that a peer in a web browser uses it too.
//!
//! The dialer opens one bidirectional stream and sends the 32-byte passphrase. After that, each
//! message is its length (`u32`, big-endian) and the `postcard` encoding of a [`PeerMessage`].

use automerge::ChangeHash;
use serde::{Deserialize, Serialize};

use crate::types::EphemeralMessage;

/// Changes whenever peers of different versions cannot understand each other, so that they fail
/// to connect with a clear message instead of disconnecting after every message.
pub const ALPN: &[u8] = b"/teamtype-fork/6";

/// For connections whose streams reach the port that the sharer forwards (`peer::tunnel`). Each
/// stream starts with the passphrase.
pub const TUNNEL_ALPN: &[u8] = b"/teamtype-tunnel/0";

#[derive(Deserialize, Serialize)]
/// The `PeerMessage` is used for peer to peer data exchange.
pub enum PeerMessage {
    /// The Sync message contains the changes to the CRDT
    Sync(Vec<u8>),
    /// The Ephemeral message currently is used for cursor messages, but can later be used for
    /// other things that should not be persisted.
    Ephemeral(EphemeralMessage),
    GitRequest(Request),
    GitInput(u64, Vec<u8>),
    GitInputAck(u64),
    GitResponse(u64, Response),
    GitCancel(u64),
    GitAck(u64),
    /// Sent first: the sender's history ID, or an empty string.
    Hello(String),
    /// Keeps the ordered sync stream active so stalled reads cause a reconnect.
    Heartbeat,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Request {
    pub id: u64,
    pub(crate) args: Vec<Vec<u8>>,
    pub(crate) cwd: Vec<u8>,
    pub heads: Vec<ChangeHash>,
    pub(crate) terminal: Option<Terminal>,
    /// The guest's Git name and email; the sharer decides whether to use it.
    pub identity: Option<crate::git_identity::Identity>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Response {
    Accepted,
    Queued(String),
    Stdout(Vec<u8>),
    Stderr(Vec<u8>),
    Exit(i32, Vec<ChangeHash>),
    Error(String),
    Started,
}

impl Response {
    pub fn finished(&self) -> bool {
        matches!(self, Self::Exit(..) | Self::Error(_))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Terminal {
    pub(crate) size: [u16; 2],
    pub(crate) term: String,
}

/// Whether `message` equals the last one sent; records it as the last one otherwise.
pub fn repeats(last: &mut Option<Vec<u8>>, message: &[u8]) -> bool {
    if last.as_deref() == Some(message) {
        return true;
    }
    *last = Some(message.to_vec());
    false
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;

    use automerge::ChangeHash;

    use super::*;
    use crate::git_identity::Identity;
    use crate::path::RelativePath;
    use crate::types::{CursorState, Position, Range};

    /// The protocol's name and, per message, the bytes that peers of that name exchange.
    const SPOKEN: (&[u8], &str) = (
        b"/teamtype-fork/6",
        concat!(
            "00020102\n",
            "01026964ac02010341646103612f620101020304\n",
            "02ac0201036c6f67037375620140303730373037303730373037303730373037",
            "3037303730373037303730373037303730373037303730373037303730373037",
            "303730373037303730373037303701185005787465726d01034164610f616461",
            "406578616d706c652e6f7267\n",
            "03ac020103\n",
            "04ac02\n",
            "06ac02\n",
            "07ac02\n",
            "0807686973746f7279\n",
            "09\n",
            "05ac0200\n",
            "05ac0201056c61746572\n",
            "05ac02020101\n",
            "05ac02030102\n",
            "05ac020401014030373037303730373037303730373037303730373037303730",
            "3730373037303730373037303730373037303730373037303730373037303730",
            "37303730373037\n",
            "05ac0205026e6f\n",
            "05ac0206\n",
        ),
    );

    /// Every kind of message, each with every field filled. A new variant does not compile until
    /// it is listed here.
    fn every_message() -> Vec<PeerMessage> {
        fn listed(message: &PeerMessage) {
            match message {
                PeerMessage::Sync(_)
                | PeerMessage::Ephemeral(_)
                | PeerMessage::GitRequest(_)
                | PeerMessage::GitInput(..)
                | PeerMessage::GitInputAck(_)
                | PeerMessage::GitResponse(
                    _,
                    Response::Accepted
                    | Response::Queued(_)
                    | Response::Stdout(_)
                    | Response::Stderr(_)
                    | Response::Exit(..)
                    | Response::Error(_)
                    | Response::Started,
                )
                | PeerMessage::GitCancel(_)
                | PeerMessage::GitAck(_)
                | PeerMessage::Hello(_)
                | PeerMessage::Heartbeat => {}
            }
        }
        let heads = vec![ChangeHash([7; 32])];
        let position = |line, character| Position { line, character };
        let request = Request {
            id: 300,
            args: vec![b"log".to_vec()],
            cwd: b"sub".to_vec(),
            heads: heads.clone(),
            terminal: Some(Terminal {
                size: [24, 80],
                term: "xterm".into(),
            }),
            identity: Some(Identity {
                name: "Ada".into(),
                email: "ada@example.org".into(),
            }),
        };
        let cursor = EphemeralMessage {
            cursor_id: "id".into(),
            sequence_number: 300,
            cursor_state: CursorState {
                name: Some("Ada".into()),
                file_path: RelativePath::new("a/b"),
                ranges: vec![Range {
                    start: position(1, 2),
                    end: position(3, 4),
                }],
            },
        };
        let responses = [
            Response::Accepted,
            Response::Queued("later".into()),
            Response::Stdout(vec![1]),
            Response::Stderr(vec![2]),
            Response::Exit(-1, heads),
            Response::Error("no".into()),
            Response::Started,
        ];
        let mut messages = vec![
            PeerMessage::Sync(vec![1, 2]),
            PeerMessage::Ephemeral(cursor),
            PeerMessage::GitRequest(request),
            PeerMessage::GitInput(300, vec![3]),
            PeerMessage::GitInputAck(300),
            PeerMessage::GitCancel(300),
            PeerMessage::GitAck(300),
            PeerMessage::Hello("history".into()),
            PeerMessage::Heartbeat,
        ];
        messages.extend(responses.map(|response| PeerMessage::GitResponse(300, response)));
        messages.iter().for_each(listed);
        messages
    }

    #[test]
    fn a_changed_wire_format_needs_a_new_protocol_name() {
        let mut bytes = String::new();
        for message in every_message() {
            for byte in postcard::to_allocvec(&message).expect("encoded") {
                write!(bytes, "{byte:02x}").expect("written");
            }
            bytes.push('\n');
        }
        assert_eq!(
            (ALPN, bytes.as_str()),
            SPOKEN,
            "Peers that speak {} would no longer understand each other. Raise the number in \
             `ALPN`, then record both in `SPOKEN`.",
            String::from_utf8_lossy(SPOKEN.0),
        );
    }
}
