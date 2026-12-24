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
