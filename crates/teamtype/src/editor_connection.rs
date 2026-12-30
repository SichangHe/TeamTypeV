// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use tracing::debug;

use crate::{
    config::AppConfig,
    conn_core::Sessions,
    editor_protocol::{
        EditorProtocolMessageError, EditorProtocolMessageFromEditor, EditorProtocolMessageToEditor,
    },
    ot::OTServer,
    path::{AbsolutePath, FileUri, RelativePath},
    sandbox,
    types::{ComponentMessage, CursorState, RevisionedEditorTextDelta},
};

/// Represents a connection to an editor. Handles the OT. To keep the code testable and sync, we do
/// the actual sending of messages in the daemon, and the functions here just *calculate* them.
#[must_use]
pub struct EditorConnection {
    id: String,
    // TODO: Feels duplicated here?
    app_config: AppConfig,
    /// There's one [`OTServer`] per open buffer.
    ot_servers: Sessions<OTServer>,
    /// The name other people see.
    username: Option<String>,
}

impl EditorConnection {
    pub fn new(id: String, app_config: AppConfig) -> Self {
        Self {
            id,
            username: app_config.username.clone(),
            app_config,
            ot_servers: Sessions::new(),
        }
    }

    #[cfg(test)]
    pub fn debug_ot(&self, file_path: &RelativePath) -> String {
        format!("{:?}", self.ot_servers.get(file_path.as_bytes()))
    }

    /// The text that the editor has once it got everything; `None` if the file is not open.
    pub fn server_text(&self, file_path: &RelativePath) -> Option<&str> {
        self.ot_servers
            .get(file_path.as_bytes())
            .map(OTServer::current_content)
    }

    /// The editor's text once it got everything, and how many of its edits are in it.
    pub fn state(&self, file_path: &RelativePath) -> Option<(&str, usize)> {
        let server = self.ot_servers.get(file_path.as_bytes())?;
        Some((server.current_content(), server.editor_revision()))
    }

    #[must_use]
    pub fn owns(&self, file_path: &RelativePath) -> bool {
        self.ot_servers.contains(file_path.as_bytes())
    }

    /// Requires a fresh open after the shared file stops being text.
    pub fn invalidate_file(&mut self, file_path: &RelativePath) {
        self.ot_servers.drop_file(file_path.as_bytes());
    }

    /// A message from inside is either an edit from another local editor or an edit that came
    /// from another peer but is prepared to be applied to all components.
    #[must_use]
    pub fn message_from_inside(
        &mut self,
        message: &ComponentMessage,
    ) -> Vec<EditorProtocolMessageToEditor> {
        match message {
            ComponentMessage::Edit { file_path, delta } => {
                if let Some(ot_server) = self.ot_servers.get_mut(file_path.as_bytes()) {
                    debug!("Applying incoming CRDT patch for {file_path}");
                    let rev_text_delta_for_editor = ot_server.apply_crdt_change(delta).expect("Failed to apply delta originating from another component to OT Server. Probably the delta is invalid.");

                    let uri = AbsolutePath::from_parts(&self.app_config.base_dir, file_path)
                        .expect("Should be able to construct absolute URI")
                        .to_file_uri();

                    vec![EditorProtocolMessageToEditor::Edit {
                        uri: uri.to_string(),
                        delta: rev_text_delta_for_editor.delta,
                        revision: rev_text_delta_for_editor.revision,
                    }]
                } else {
                    // We don't have the file open, just do nothing.
                    vec![]
                }
            }
            ComponentMessage::Cursor {
                cursor_id,
                cursor_state,
            } => {
                // A peer chooses the path in its cursor: ignore one that names no shared file
                // instead of crashing every other daemon.
                let Ok(path) =
                    AbsolutePath::from_parts(&self.app_config.base_dir, &cursor_state.file_path)
                else {
                    debug!(
                        "Ignoring a cursor for the invalid path {}",
                        cursor_state.file_path
                    );
                    return vec![];
                };
                let uri = path.to_file_uri();

                vec![EditorProtocolMessageToEditor::Cursor {
                    userid: cursor_id.clone(),
                    name: cursor_state.name.clone(),
                    uri: uri.to_string(),
                    ranges: cursor_state.ranges.clone(),
                }]
            }
            _ => {
                debug!("Ignoring message from inside: {message:#?}");
                vec![]
            }
        }
    }

    /// When processing an edit, this method will return edits that should be sent to the editor.
    /// These edits that are returned are transformed edits, which take into account what the
    /// editor has missed.
    pub fn message_from_editor(
        &mut self,
        allow_file_creation: bool,
        message: &EditorProtocolMessageFromEditor,
    ) -> Result<(ComponentMessage, Vec<EditorProtocolMessageToEditor>), EditorProtocolMessageError>
    {
        #[expect(clippy::needless_pass_by_value)] // map_err takes by value
        fn anyhow_err_to_protocol_err(error: anyhow::Error) -> EditorProtocolMessageError {
            EditorProtocolMessageError {
                code: -1, // TODO: Should the error codes differ per error?
                message: error.to_string(),
                data: None,
            }
        }

        match message {
            EditorProtocolMessageFromEditor::Open {
                uri,
                content,
                saves_file,
                daemon_writes,
                ..
            } => {
                if *saves_file || !*daemon_writes {
                    return Err(EditorProtocolMessageError {
                        code: -1,
                        message:
                            "Update the editor plugin: shared files must be written by the daemon"
                                .into(),
                        data: None,
                    });
                }
                let uri = FileUri::try_from(uri.clone()).map_err(anyhow_err_to_protocol_err)?;
                let absolute_path = uri.to_absolute_path();
                let relative_path =
                    RelativePath::try_from_absolute(&self.app_config.base_dir, &absolute_path)
                        .map_err(anyhow_err_to_protocol_err)?;

                debug!("Got an 'open' message for {relative_path}");
                if !sandbox::exists(&self.app_config.base_dir, &absolute_path)
                    .map_err(anyhow_err_to_protocol_err)?
                {
                    if !allow_file_creation {
                        return Err(EditorProtocolMessageError {
                            code: -1,
                            message: "Git is running; retry opening when the command finishes"
                                .into(),
                            data: None,
                        });
                    }
                    // Creating nonexisting files allows us to traverse this file for whether it's
                    // ignored, which is needed to even be allowed to open it.
                    sandbox::write_file(&self.app_config.base_dir, &absolute_path, b"")
                        .map_err(anyhow_err_to_protocol_err)?;
                }

                // We only want to process these messages for files that are not ignored.
                if sandbox::ignored(&self.app_config, &absolute_path)
                    .map_err(anyhow_err_to_protocol_err)?
                {
                    return Err(EditorProtocolMessageError {
                        code: -1,
                        message: format!("File {absolute_path} is ignored"),
                        data: Some("This file should not be shared with other peers".into()),
                    });
                }

                let bytes = sandbox::read_file(&self.app_config.base_dir, &absolute_path)
                    .map_err(anyhow_err_to_protocol_err)?;
                if std::str::from_utf8(&bytes).is_err() {
                    return Err(EditorProtocolMessageError {
                        code: -1,
                        message: "Only UTF-8 files can be shared with an editor".into(),
                        data: None,
                    });
                }
                let ot_server = OTServer::new(content.clone());
                self.ot_servers
                    .open(relative_path.as_bytes().to_vec(), ot_server);

                Ok((
                    ComponentMessage::Open {
                        file_path: relative_path,
                        content: content.clone(),
                    },
                    vec![],
                ))
            }
            EditorProtocolMessageFromEditor::Close { uri } => {
                let uri = FileUri::try_from(uri.clone()).map_err(anyhow_err_to_protocol_err)?;
                let absolute_path = uri.to_absolute_path();
                let relative_path =
                    RelativePath::try_from_absolute(&self.app_config.base_dir, &absolute_path)
                        .map_err(anyhow_err_to_protocol_err)?;

                debug!("Got a 'close' message for {relative_path}");
                self.ot_servers.drop_file(relative_path.as_bytes());

                Ok((
                    ComponentMessage::Close {
                        file_path: relative_path,
                    },
                    vec![],
                ))
            }
            EditorProtocolMessageFromEditor::Edit {
                uri,
                revision,
                delta,
                ..
            } => {
                debug!(
                    "Handling RevDelta from editor: revision {:#?}, delta {:#?}",
                    revision, delta
                );

                let uri = FileUri::try_from(uri.clone()).map_err(anyhow_err_to_protocol_err)?;
                let absolute_path = uri.to_absolute_path();
                let relative_path =
                    RelativePath::try_from_absolute(&self.app_config.base_dir, &absolute_path)
                        .map_err(anyhow_err_to_protocol_err)?;

                if !self.ot_servers.contains(relative_path.as_bytes()) {
                    return Err(EditorProtocolMessageError {
                        code: -1,
                        message: "File not found".into(),
                        data: Some(
                            "Please stop sending edits for this file or 'open' it before.".into(),
                        ),
                    });
                }

                let ot_server = self
                    .ot_servers
                    .get_mut(relative_path.as_bytes())
                    .expect("Could not find OT server.");

                let rev_delta = RevisionedEditorTextDelta {
                    revision: *revision,
                    delta: delta.clone(),
                };

                let Ok((delta_for_crdt, rev_deltas_for_editor)) =
                    ot_server.apply_editor_operation(rev_delta)
                else {
                    // The editor applied this edit and counted it, but we did not, so the daemon
                    // no longer knows the editor's text. Forget the file for this editor until it
                    // opens it again; the open answer then makes the editor match the daemon.
                    self.ot_servers.drop_file(relative_path.as_bytes());
                    return Err(EditorProtocolMessageError {
                        code: -1,
                        message: "Invalid edit".into(),
                        data: Some(
                            "This edit can not be applied to the current document content. This is probably a bug in the editor plugin. Open the file again to resynchronize.".into(),
                        ),
                    });
                };

                let uri = AbsolutePath::from_parts(&self.app_config.base_dir, &relative_path)
                    .expect("Should be able to construct absolute URI")
                    .to_file_uri();

                let messages_to_editor = rev_deltas_for_editor
                    .into_iter()
                    .map(|rev_delta_for_editor| EditorProtocolMessageToEditor::Edit {
                        uri: uri.to_string(),
                        delta: rev_delta_for_editor.delta,
                        revision: rev_delta_for_editor.revision,
                    })
                    .collect();

                Ok((
                    ComponentMessage::Edit {
                        file_path: relative_path,
                        delta: delta_for_crdt,
                    },
                    messages_to_editor,
                ))
            }
            EditorProtocolMessageFromEditor::Cursor { uri, ranges } => {
                let uri = FileUri::try_from(uri.clone()).map_err(anyhow_err_to_protocol_err)?;
                let absolute_path = uri.to_absolute_path();
                let relative_path =
                    RelativePath::try_from_absolute(&self.app_config.base_dir, &absolute_path)
                        .map_err(anyhow_err_to_protocol_err)?;

                Ok((
                    ComponentMessage::Cursor {
                        cursor_id: self.id.clone(),
                        cursor_state: CursorState {
                            name: self.username.clone(),
                            file_path: relative_path,
                            ranges: ranges.clone(),
                        },
                    },
                    vec![],
                ))
            }
            EditorProtocolMessageFromEditor::DaemonWriter { .. }
            | EditorProtocolMessageFromEditor::Applied { .. }
            | EditorProtocolMessageFromEditor::Save { .. } => {
                unreachable!("Handled by document actor")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use pretty_assertions::assert_eq;
    use tempfile::tempdir;

    use super::*;
    use crate::types::factories::*;

    #[test]
    fn legacy_and_binary_editor_opens_are_rejected() {
        let dir = tempdir().expect("directory");
        let file = dir.path().join("file");
        fs::write(&file, "outside").expect("text");
        let config = AppConfig {
            base_dir: dir.path().into(),
            ..Default::default()
        };
        let mut connection = EditorConnection::new("test".into(), config);
        for (saves_file, daemon_writes) in [(true, false), (false, false), (true, true)] {
            assert!(
                connection
                    .message_from_editor(
                        true,
                        &EditorProtocolMessageFromEditor::Open {
                            uri: format!("file://{}", file.display()),
                            content: "stale".into(),
                            saves_file,
                            daemon_writes,
                            session: None,
                            version: None,
                        }
                    )
                    .is_err()
            );
            assert!(!connection.owns(&RelativePath::new("file")));
            assert_eq!(fs::read(&file).expect("unchanged"), b"outside");
        }
        fs::write(&file, [0xff]).expect("binary");
        assert!(
            connection
                .message_from_editor(
                    true,
                    &EditorProtocolMessageFromEditor::Open {
                        uri: format!("file://{}", file.display()),
                        content: "decoded".into(),
                        saves_file: false,
                        daemon_writes: true,
                        session: None,
                        version: None,
                    }
                )
                .is_err()
        );
        assert_eq!(fs::read(file).expect("unchanged binary"), [0xff]);
    }

    #[test]
    fn rejected_edits_do_not_open_close_or_corrupt_sessions() {
        let dir = tempdir().expect("directory");
        let base = dir.path().canonicalize().expect("canonical");
        fs::write(base.join("file"), "hello").expect("text");
        let config = AppConfig {
            base_dir: base.clone(),
            ..Default::default()
        };
        let mut connection = EditorConnection::new("1".into(), config);
        let uri = format!("file://{}/file", base.display());
        let edit = |revision, delta| EditorProtocolMessageFromEditor::Edit {
            uri: uri.clone(),
            revision,
            delta,
            session: None,
            n: None,
        };
        // Editing a file that is not open is an error and does not open it.
        assert!(
            connection
                .message_from_editor(true, &edit(0, ed_delta_single((0, 0), (0, 0), "x")))
                .is_err()
        );
        assert!(!connection.owns(&RelativePath::new("file")));
        connection
            .message_from_editor(
                true,
                &EditorProtocolMessageFromEditor::Open {
                    uri: uri.clone(),
                    content: "hello".into(),
                    saves_file: false,
                    daemon_writes: true,
                    session: None,
                    version: None,
                },
            )
            .expect("open");
        // A revision from the future, a range past the end, and a huge revision are rejected.
        for bad in [
            edit(5, ed_delta_single((0, 0), (0, 0), "x")),
            edit(usize::MAX, ed_delta_single((0, 0), (0, 0), "x")),
            edit(0, ed_delta_single((0, 99), (0, 99), "x")),
        ] {
            assert!(connection.message_from_editor(true, &bad).is_err());
            // The daemon cannot know what the editor did with a rejected edit, so it stops
            // tracking the file for this editor until the editor opens it again.
            assert!(!connection.owns(&RelativePath::new("file")));
            connection
                .message_from_editor(
                    true,
                    &EditorProtocolMessageFromEditor::Open {
                        uri: uri.clone(),
                        content: "hello".into(),
                        saves_file: false,
                        daemon_writes: true,
                        session: None,
                        version: None,
                    },
                )
                .expect("reopen");
            assert!(connection.owns(&RelativePath::new("file")));
        }
    }

    /// An edit the daemon rejects was still applied by the editor (the editor counts every edit
    /// it sends). Keeping the file open would make the daemon send deltas computed against text
    /// the editor no longer has, so editor and daemon would silently diverge.
    #[test]
    fn rejected_edit_does_not_leave_editor_and_daemon_diverged() {
        let dir = tempdir().expect("directory");
        let base = dir.path().canonicalize().expect("canonical");
        fs::write(base.join("file"), "hello").expect("text");
        let config = AppConfig {
            base_dir: base.clone(),
            ..Default::default()
        };
        let mut connection = EditorConnection::new("1".into(), config);
        let uri = format!("file://{}/file", base.display());
        let open = EditorProtocolMessageFromEditor::Open {
            uri: uri.clone(),
            content: "hello".into(),
            saves_file: false,
            daemon_writes: true,
            session: None,
            version: None,
        };
        connection.message_from_editor(true, &open).expect("open");
        // An edit with two operations is rejected (not supported), yet the editor applied it.
        let mut two_ops = ed_delta_single((0, 0), (0, 0), "X");
        two_ops.0.extend(ed_delta_single((0, 5), (0, 5), "Y").0);
        let bad = EditorProtocolMessageFromEditor::Edit {
            uri,
            revision: 0,
            delta: two_ops,
            session: None,
            n: None,
        };
        assert!(connection.message_from_editor(true, &bad).is_err());
        // Another peer's change arrives. It must not be forwarded to a buffer the daemon cannot
        // track: the editor holds "XhelloY", the daemon "hello".
        let from_peer = ComponentMessage::Edit {
            file_path: RelativePath::new("file"),
            delta: insert(0, "!"),
        };
        let forwarded = connection.message_from_inside(&from_peer);
        assert_eq!(forwarded.len(), 0, "{forwarded:?}");
        // After the editor opens the file again, the daemon resynchronizes it.
        connection.message_from_editor(true, &open).expect("reopen");
        assert!(connection.owns(&RelativePath::new("file")));
    }

    #[test]
    fn opening_file_in_wrong_dir_fails() {
        let dir = tempdir().expect("Failed to create temp directory");

        let app_config = AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..Default::default()
        };

        let mut editor_connection = EditorConnection::new("1".to_string(), app_config);

        let result = editor_connection.message_from_editor(
            true,
            &EditorProtocolMessageFromEditor::Open {
                uri: "file:///foobar/file".to_string(),
                content: String::new(),
                saves_file: false,
                daemon_writes: true,
                session: None,
                version: None,
            },
        );

        assert!(result.is_err());
    }

    #[test]
    fn edits_are_oted() {
        let dir = tempdir().expect("Failed to create temp directory");
        let file = dir.path().join("file");
        fs::write(&file, "hello").expect("Failed to write file");

        let app_config = AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..Default::default()
        };

        let mut editor_connection = EditorConnection::new("1".to_string(), app_config);

        // Editor opens the file.
        let result = editor_connection.message_from_editor(
            true,
            &EditorProtocolMessageFromEditor::Open {
                uri: format!("file://{}", file.display()),
                content: "initial content".to_string(),
                saves_file: false,
                daemon_writes: true,
                session: None,
                version: None,
            },
        );
        assert_eq!(
            result,
            Ok((
                ComponentMessage::Open {
                    file_path: RelativePath::new("file"),
                    content: "initial content".to_string(),
                },
                vec![]
            ))
        );

        // Daemon sends an edit.
        let delta = insert(1, "x"); // hello -> hxello
        let result = editor_connection.message_from_inside(&ComponentMessage::Edit {
            file_path: RelativePath::new("file"),
            delta,
        });
        assert_eq!(
            result,
            vec![EditorProtocolMessageToEditor::Edit {
                uri: format!("file://{}", file.display()),
                revision: 0,
                delta: ed_delta_single((0, 1), (0, 1), "x")
            }]
        );

        // Editor sends an edit.
        let result = editor_connection.message_from_editor(
            true,
            &EditorProtocolMessageFromEditor::Edit {
                uri: format!("file://{}", file.display()),
                revision: 0,
                delta: ed_delta_single((0, 3), (0, 3), "y"),
                session: None,
                n: None,
            },
        );
        let (inside_message, messages_to_editor) = result.unwrap();
        let delta = insert(4, "y"); // Position gets transformed!
        assert_eq!(
            inside_message,
            ComponentMessage::Edit {
                file_path: RelativePath::new("file"),
                delta
            }
        );
        assert_eq!(
            messages_to_editor,
            vec![EditorProtocolMessageToEditor::Edit {
                uri: format!("file://{}", file.display()),
                revision: 1,
                delta: ed_delta_single((0, 1), (0, 1), "x") // Delta is still the
                                                            // same.
            }]
        );
    }
}
