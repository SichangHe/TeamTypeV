// SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use anyhow::bail;
use serde::{Deserialize, Serialize};

use crate::types::{CursorId, EditorTextDelta, Range};

type DocumentUri = String;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum OutgoingMessage {
    Notification(EditorProtocolMessageToEditor),
    Response(JSONRPCResponse),
}

impl OutgoingMessage {
    pub fn to_jsonrpc(&self) -> Result<String, anyhow::Error> {
        let json_value =
            serde_json::to_value(self).expect("Failed to convert editor message to a JSON value");
        if let serde_json::Value::Object(mut map) = json_value {
            map.insert("jsonrpc".to_string(), "2.0".into());
            let payload = serde_json::to_string(&map)?;
            Ok(payload)
        } else {
            bail!("EditorProtocolMessage was not serialized to a map");
        }
    }
}

/// An identifier based on the [JSON-RPC spec](https://www.jsonrpc.org/specification):
///
/// > An identifier established by the Client that MUST contain a String, Number, or NULL value if
/// > included. If it is not included it is assumed to be a notification. The value SHOULD normally
/// > not be Null [1](https://www.jsonrpc.org/specification#id1) and Numbers SHOULD NOT contain
/// > fractional parts [2](https://www.jsonrpc.org/specification#id2)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum JSONRPCId {
    Usize(usize),
    String(String),
    /// Any other JSON number (negative or fractional), echoed back unchanged so such a request
    /// is answered rather than mistaken for a notification.
    Number(serde_json::Number),
}

impl From<usize> for JSONRPCId {
    fn from(value: usize) -> Self {
        Self::Usize(value)
    }
}

impl From<String> for JSONRPCId {
    fn from(value: String) -> Self {
        Self::String(value)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum IncomingMessage {
    Request {
        id: JSONRPCId,
        #[serde(flatten)]
        payload: EditorProtocolMessageFromEditor,
    },
    Notification {
        #[serde(flatten)]
        payload: EditorProtocolMessageFromEditor,
    },
}
impl IncomingMessage {
    pub fn from_jsonrpc(jsonrpc: &str) -> Result<Self, anyhow::Error> {
        let message = serde_json::from_str(jsonrpc)?;
        Ok(message)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "method", content = "params", rename_all = "camelCase")]
pub enum EditorProtocolMessageToEditor {
    Edit {
        uri: DocumentUri,
        revision: usize,
        delta: EditorTextDelta,
    },
    /// Only to a connection that asked for versions: with all the daemon's edits sent so far, and
    /// its own up to `revision`, the editor's text of the file is the document's at `heads`.
    Version {
        uri: DocumentUri,
        revision: usize,
        heads: Vec<String>,
    },
    Cursor {
        userid: CursorId,
        name: Option<String>,
        uri: DocumentUri,
        ranges: Vec<Range>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum JSONRPCResponse {
    RequestSuccess {
        id: JSONRPCId,
        result: serde_json::Value,
    },
    RequestError {
        // id must be Null if there was an error detecting the id in the Request Object.
        id: Option<JSONRPCId>,
        error: EditorProtocolMessageError,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EditorProtocolMessageError {
    pub code: i32,
    pub message: String,
    pub data: Option<String>,
}

/// A version of the shared document, from which an editor's text of a file comes.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Version {
    pub heads: Vec<String>,
    /// The daemon's edits that the editor's text lacks to be the document's at `heads`, as sent.
    #[serde(default)]
    pub ahead: Vec<EditorTextDelta>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "method", content = "params", rename_all = "camelCase")]
pub enum EditorProtocolMessageFromEditor {
    DaemonWriter {
        #[serde(default, rename = "namedEdits", skip_serializing_if = "is_false")]
        named_edits: bool,
        /// Ask for `version` notifications.
        #[serde(default, skip_serializing_if = "is_false")]
        versions: bool,
    },
    /// Which edits of `session` the document has, asked after a connection ended. See `named_edits`.
    Applied {
        uri: DocumentUri,
        session: String,
    },
    Save {
        uri: DocumentUri,
    },
    Open {
        uri: DocumentUri,
        content: String,
        /// The editor saves the file after each change, so the daemon must not also write it.
        #[serde(default, rename = "savesFile")]
        saves_file: bool,
        #[serde(default, rename = "daemonWrites")]
        daemon_writes: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        session: Option<String>,
        /// Where `content` comes from, if the daemon told it: the difference to the shared text is
        /// then known, not guessed.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        version: Option<Version>,
    },
    Close {
        uri: DocumentUri,
    },
    Edit {
        uri: DocumentUri,
        revision: usize,
        delta: EditorTextDelta,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        session: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        n: Option<u64>,
    },
    Cursor {
        uri: DocumentUri,
        ranges: Vec<Range>,
    },
}

#[expect(clippy::trivially_copy_pass_by_ref)] // serde passes a reference
const fn is_false(value: &bool) -> bool {
    !*value
}

#[cfg(test)]
mod test_serde {

    use pretty_assertions::assert_eq;

    use super::*;

    #[test]
    fn open() {
        let message = IncomingMessage::from_jsonrpc(
            r#"{"jsonrpc":"2.0","id":1,"method":"open","params":{"uri":"file:\/\/\/tmp\/file","content":"initial content"}}"#,
        );
        assert_eq!(
            message.unwrap(),
            IncomingMessage::Request {
                id: 1.into(),
                payload: EditorProtocolMessageFromEditor::Open {
                    uri: "file:///tmp/file".into(),
                    content: "initial content".to_string(),
                    saves_file: false,
                    daemon_writes: false,
                    session: None,
                    version: None,
                }
            }
        );
    }

    #[test]
    fn open_with_string_id() {
        let message = IncomingMessage::from_jsonrpc(
            r#"{"jsonrpc":"2.0","id":"1","method":"open","params":{"uri":"file:\/\/\/tmp\/file","content":"initial content"}}"#,
        );
        assert_eq!(
            message.unwrap(),
            IncomingMessage::Request {
                id: "1".to_string().into(),
                payload: EditorProtocolMessageFromEditor::Open {
                    uri: "file:///tmp/file".into(),
                    content: "initial content".to_string(),
                    saves_file: false,
                    daemon_writes: false,
                    session: None,
                    version: None,
                }
            }
        );
    }

    #[test]
    fn malformed_messages_are_errors_not_panics() {
        for bad in [
            "",
            "{",
            "null",
            "[]",
            r#"{"jsonrpc":"2.0","method":"nope","params":{}}"#,
            r#"{"jsonrpc":"2.0","method":"open","params":{}}"#,
            r#"{"jsonrpc":"2.0","method":"edit","params":{"uri":"file:///f","revision":-1,"delta":[]}}"#,
            r#"{"jsonrpc":"2.0","method":"edit","params":{"uri":"file:///f","revision":18446744073709551616,"delta":[]}}"#,
            r#"{"jsonrpc":"2.0","method":"edit","params":{"uri":"file:///f","revision":"1","delta":[]}}"#,
        ] {
            assert!(
                IncomingMessage::from_jsonrpc(bad).is_err(),
                "accepted {bad}"
            );
        }
    }

    #[test]
    fn fractional_and_negative_ids_are_requests() {
        for id in ["1.5", "-3"] {
            let message = IncomingMessage::from_jsonrpc(&format!(
                r#"{{"jsonrpc":"2.0","id":{id},"method":"close","params":{{"uri":"file:///f"}}}}"#
            ))
            .expect("parse");
            let IncomingMessage::Request { id: got, .. } = message else {
                panic!("id {id} treated as a notification");
            };
            let response = OutgoingMessage::Response(JSONRPCResponse::RequestSuccess {
                id: got,
                result: "success".into(),
            });
            assert!(
                response
                    .to_jsonrpc()
                    .expect("json")
                    .contains(&format!(r#""id":{id}"#))
            );
        }
    }

    #[test]
    fn success() {
        let message = OutgoingMessage::Response(JSONRPCResponse::RequestSuccess {
            id: 1.into(),
            result: "success".into(),
        });
        let jsonrpc = message.to_jsonrpc();
        assert_eq!(
            jsonrpc.unwrap(),
            r#"{"id":1,"jsonrpc":"2.0","result":"success"}"#
        );
    }

    #[test]
    fn success_with_string_id() {
        let message = OutgoingMessage::Response(JSONRPCResponse::RequestSuccess {
            id: "1".to_string().into(),
            result: "success".into(),
        });
        let jsonrpc = message.to_jsonrpc();
        assert_eq!(
            jsonrpc.unwrap(),
            r#"{"id":"1","jsonrpc":"2.0","result":"success"}"#
        );
    }

    #[test]
    fn error() {
        let message = OutgoingMessage::Response(JSONRPCResponse::RequestError {
            id: Some(1.into()),
            error: EditorProtocolMessageError {
                code: -1,
                message: "title".into(),
                data: Some("content".into()),
            },
        });
        let jsonrpc = message.to_jsonrpc();
        assert_eq!(
            jsonrpc.unwrap(),
            r#"{"error":{"code":-1,"data":"content","message":"title"},"id":1,"jsonrpc":"2.0"}"#
        );
    }
}
