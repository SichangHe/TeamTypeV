// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! This module is all about daemon to editor communication.

use std::io::ErrorKind;
use std::os::unix::{fs::PermissionsExt, net::UnixStream as StdUnixStream};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs};

use anyhow::bail;
use anyhow::{Context, Result};
use futures::{SinkExt, StreamExt};
use nix::sys::resource::{Resource, getrlimit};
use tokio::{
    io::WriteHalf,
    net::{UnixListener, UnixStream},
    sync::{Semaphore, oneshot},
};
use tokio_util::{
    bytes::BytesMut,
    codec::{Decoder, Encoder, FramedRead, FramedWrite, LinesCodec},
};
use tracing::{debug, error, info, warn};

use crate::daemon::{DocMessage, DocumentActorHandle};
use crate::editor_protocol::{
    EditorProtocolMessageError, IncomingMessage, JSONRPCResponse, OutgoingMessage,
};
use crate::{config, sandbox, store};

pub type EditorId = usize;

#[derive(Debug)]
pub struct OutgoingProtocolCodec;

impl Encoder<OutgoingMessage> for OutgoingProtocolCodec {
    type Error = anyhow::Error;

    fn encode(&mut self, item: OutgoingMessage, dst: &mut BytesMut) -> Result<(), Self::Error> {
        let payload = item.to_jsonrpc()?;
        dst.extend_from_slice(format!("{payload}\n").as_bytes());
        Ok(())
    }
}

#[derive(Debug)]
pub struct IncomingProtocolCodec;

impl Decoder for IncomingProtocolCodec {
    type Error = anyhow::Error;
    type Item = IncomingMessage;

    fn decode(&mut self, src: &mut BytesMut) -> Result<Option<Self::Item>, Self::Error> {
        LinesCodec::new()
            .decode(src)?
            .map(|line| IncomingMessage::from_jsonrpc(&line))
            .transpose()
    }
}

/// Restricts the socket's parent directory to the current user, removing group and other
/// permissions if necessary.
fn make_user_accessible_only(socket_path: &Path) -> Result<()> {
    let parent_dir = socket_path
        .parent()
        .context("The socket path should not be the root directory")?;
    let current_permissions = fs::metadata(parent_dir)
        .with_context(|| {
            format!(
                "Expected to have access to metadata of the socket's parent directory: {}",
                parent_dir.display()
            )
        })?
        .permissions()
        .mode();
    // Group and others should not have any permissions.
    if current_permissions & 0o077 != 0 {
        let new_permissions = current_permissions & !0o077;
        fs::set_permissions(parent_dir, fs::Permissions::from_mode(new_permissions))
            .with_context(|| {
                format!(
                    "For security reasons, the parent directory of the socket must only be accessible by the current user, but failed to run `chmod go-rwx {}`",
                    parent_dir.display()
                )
            })?;
        warn!(
            "For security reasons, made the socket's parent directory only accessible by the current user (`chmod go-rwx {}`).",
            parent_dir.display()
        );
    }
    Ok(())
}

pub(crate) fn strip_current_dir(path: &Path) -> PathBuf {
    let Ok(cwd) = env::current_dir() else {
        return path.to_path_buf();
    };
    path.strip_prefix(&cwd)
        .map_or_else(|_| path.to_path_buf(), Path::to_path_buf)
}

/// The wait after a failed attempt to take an editor's connection.
const ACCEPT_RETRY: std::time::Duration = std::time::Duration::from_millis(100);

/// Refuses while another daemon shares this directory. To call before anything in it is changed: an
/// older program takes no lock, but it answers at its socket.
///
/// # Errors
///
/// When one answers, or when it cannot be told.
pub fn ensure_alone(base_dir: &Path) -> Result<()> {
    if !store::until_released(|| Ok(!is_running(base_dir)?))? {
        bail!(store::Busy(
            "TeamTypeV already runs for this directory, in another `teamtypev share` or `teamtypev join`. Use that one, or stop it with Ctrl+C before starting again."
                .into()
        ));
    }
    Ok(())
}

/// Whether a daemon answers at the socket of `base_dir`.
pub(crate) fn is_running(base_dir: &Path) -> Result<bool> {
    let socket_path = base_dir
        .join(config::CONFIG_DIR)
        .join(config::DEFAULT_SOCKET_NAME);
    is_answered(&socket_path)
}

fn is_answered(socket_path: &Path) -> Result<bool> {
    let mut result = StdUnixStream::connect(strip_current_dir(socket_path));
    if matches!(&result, Err(error) if error.kind() == ErrorKind::InvalidInput)
        && let (Some(dir), Some(name)) = (socket_path.parent(), socket_path.file_name())
    {
        // Too long for a socket; from inside its directory it is not.
        let previous_cwd = env::current_dir().ok();
        env::set_current_dir(dir)?;
        result = StdUnixStream::connect(name);
        if let Some(previous_cwd) = previous_cwd {
            env::set_current_dir(previous_cwd)?;
        }
    }
    match result {
        Ok(_) => Ok(true),
        Err(error) => match error.kind() {
            ErrorKind::NotFound | ErrorKind::ConnectionRefused => Ok(false),
            _ => Err(error).with_context(|| {
                format!(
                    "Could not tell whether another TeamTypeV already runs for this directory, by '{}'",
                    socket_path.display()
                )
            }),
        },
    }
}

/// # Panics
///
/// Will panic if the socket path cannot be checked, or a socket left behind cannot be removed.
pub fn spawn_socket_listener(
    socket_path: &Path,
    document_handle: DocumentActorHandle,
) -> Result<()> {
    // Make sure the parent directory of the socket is only accessible by the current user.
    make_user_accessible_only(socket_path)?;

    // Using the sandbox method here is technically unnecessary,
    // but we want to really run all path operations through the sandbox module.
    // TODO: Use correct directory as guard.
    if sandbox::exists(Path::new("/"), Path::new(&socket_path))
        .expect("Failed to check existence of path")
    {
        // If there's an existing socket, try to connect to it as a client. If that fails, we assume
        // there's no other daemon running and we can delete the socket.
        if let Some(base_dir) = socket_path.parent().and_then(Path::parent) {
            ensure_alone(base_dir)?;
        }
        warn!(
            "The TeamTypeV that ran here before did not stop cleanly; removing the socket it left behind."
        );
        sandbox::remove_file(Path::new("/"), socket_path).expect("Could not remove socket");
    }

    // The std library function used to create sockets requires a path shorter than SUN_LEN, but the
    // length that matters is only the segment it is asked to handle. If passed an absolute path
    // here we can potentially be run in a path that exceeds the maximum (~100 chars). Passing it a
    // relative path effectively sidesteps this limitation. Stripping the leading path segments will
    // result in a relative path that won't have a long cumbersome prefix that fails safety checks.
    // The extra song and dance to change into the parent directory first is not needed by our CLI
    // (which already changes to that location) but it will make this API usable when linked as a
    // library without changing the parent thread's location for keeps.
    // The working directory may be gone (deleted under this process): then there is none to
    // return to.
    let previous_cwd = env::current_dir().ok();
    env::set_current_dir(
        socket_path
            .parent()
            .context("Invalid socket creation location")?,
    )?;
    let listener = UnixListener::bind(strip_current_dir(socket_path));
    if let Some(previous_cwd) = previous_cwd {
        env::set_current_dir(previous_cwd)?;
    }
    let listener = listener?;
    debug!("Listening on UNIX socket: {}", socket_path.display());

    tokio::spawn(async move {
        // Whether the last attempt failed: a run of failures is reported once.
        let mut failing = false;
        let most = most_editor_connections();
        let slots = Arc::new(Semaphore::new(most));
        loop {
            match listener.accept().await {
                Ok((stream, _addr)) => {
                    let slot = if let Ok(slot) = Arc::clone(&slots).try_acquire_owned() {
                        slot
                    } else {
                        error!(
                            "Could not take an editor's connection yet: {most} are open, which is half of the files that this program may open. Taking it once another one closes."
                        );
                        failing = true;
                        let slot = Arc::clone(&slots).acquire_owned().await;
                        slot.expect("the semaphore is never closed")
                    };
                    if failing {
                        info!("Editors can connect again.");
                        failing = false;
                    }
                    let id = document_handle.clone().next_connection_id();
                    let document_handle_clone = document_handle.clone();
                    tokio::spawn(async move {
                        handle_editor_connection(stream, document_handle_clone.clone(), id).await;
                        drop(slot);
                    });
                }
                // The connection that waited is gone again, or the call was interrupted:
                // nothing is wrong with accepting, the next one is taken at once.
                Err(err)
                    if matches!(
                        err.kind(),
                        ErrorKind::ConnectionAborted | ErrorKind::Interrupted
                    ) => {}
                // Such as too many open files. The editors already connected and the peers go
                // on; the connection that waits is taken once accepting works again.
                Err(err) => {
                    if !failing {
                        error!(
                            "Could not take an editor's connection: {err}. Trying again until it works."
                        );
                        failing = true;
                    }
                    tokio::time::sleep(ACCEPT_RETRY).await;
                }
            }
        }
    });

    Ok(())
}

/// Half of the files that this process may open. The rest is for saving, the network and the file
/// watcher: without any file left nothing can be saved, and on macOS the process even crashes when
/// `netdev` before 0.48.1 (through iroh) lists the network interfaces.
fn most_editor_connections() -> usize {
    let limit = getrlimit(Resource::RLIMIT_NOFILE).map_or(256, |(soft, _hard)| soft);
    usize::try_from(limit / 2)
        .unwrap_or(usize::MAX)
        .clamp(1, Semaphore::MAX_PERMITS)
}

/// Writes to an editor what waits for it, at the editor's own pace. When it is disconnected and
/// everything is written, closes this direction: the editor then sees the end of the stream.
pub(crate) async fn write_to_editor(
    stream: WriteHalf<UnixStream>,
    document_handle: DocumentActorHandle,
    editor_id: EditorId,
) -> Result<()> {
    let mut writer = FramedWrite::new(stream, OutgoingProtocolCodec);
    loop {
        let (response_tx, response) = oneshot::channel();
        document_handle
            .send_message(DocMessage::NextForEditor(editor_id, response_tx))
            .await;
        let Ok(batch) = response.await else {
            return writer.close().await;
        };
        for message in batch {
            writer.feed(message).await?;
        }
        writer.flush().await?;
    }
}

/// Also goes on reading after the document actor disconnected the editor: one that is still sending
/// would otherwise fail before it read the last answers.
pub(crate) async fn handle_editor_connection(
    stream: UnixStream,
    document_handle: DocumentActorHandle,
    editor_id: EditorId,
) {
    let (stream_read, stream_write) = tokio::io::split(stream);
    let mut reader = FramedRead::new(stream_read, IncomingProtocolCodec);

    document_handle
        .send_message(DocMessage::NewEditorConnection(editor_id))
        .await;
    let writer = write_to_editor(stream_write, document_handle.clone(), editor_id);
    let writers_handle = document_handle.clone();
    tokio::spawn(async move {
        if let Err(error) = writer.await {
            debug!("Could not write to editor #{editor_id}: {error:#}");
            writers_handle
                .send_message(DocMessage::LostEditor(editor_id))
                .await;
        }
    });
    info!("Editor #{editor_id} connected.");

    while let Some(message) = reader.next().await {
        match message {
            Ok(message) => {
                document_handle
                    .send_message(DocMessage::FromEditor(editor_id, message))
                    .await;
            }
            Err(e) => {
                let response = JSONRPCResponse::RequestError {
                    id: None,
                    error: EditorProtocolMessageError {
                        code: -32700,
                        message: format!("Invalid request: {e}"),
                        data: None,
                    },
                };
                error!("Error for JSON-RPC request: {:?}", response);
                let message = OutgoingMessage::Response(response);
                document_handle
                    .send_message(DocMessage::ToEditor(editor_id, message))
                    .await;
            }
        }
    }
    // Err(e) => {
    // }

    document_handle
        .send_message(DocMessage::CloseEditorConnection(editor_id))
        .await;
    info!("Editor #{editor_id} disconnected.");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parent_dir_permissions_are_restricted_automatically() {
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o755)).unwrap();
        make_user_accessible_only(&dir.path().join("socket")).unwrap();
        let mode = fs::metadata(dir.path()).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o700);
    }

    /// `kill -9` hits a daemon that is starting Git, and the user starts it again at once: the child
    /// that does not run Git yet has the socket for a moment more.
    #[test]
    fn a_socket_that_a_killed_daemon_leaves_open_for_a_moment_refuses_nobody() {
        let dir = tempfile::tempdir().expect("a folder");
        let config = dir.path().join(config::CONFIG_DIR);
        fs::create_dir(&config).expect("a config folder");
        let socket = config.join(config::DEFAULT_SOCKET_NAME);
        let listener = std::os::unix::net::UnixListener::bind(socket).expect("a socket");
        let left_open = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(200));
            drop(listener);
        });
        ensure_alone(dir.path()).expect("nobody shares the folder");
        left_open.join().expect("closed");
    }

    /// A client that cannot save for itself because a daemon just started waits, instead of failing.
    #[test]
    fn a_folder_with_a_daemon_is_refused_as_busy() {
        let dir = tempfile::tempdir().expect("a folder");
        let config = dir.path().join(config::CONFIG_DIR);
        fs::create_dir(&config).expect("a config folder");
        let socket = config.join(config::DEFAULT_SOCKET_NAME);
        let _listener = std::os::unix::net::UnixListener::bind(socket).expect("a socket");
        let refusal = ensure_alone(dir.path()).expect_err("it is shared");
        assert!(refusal.is::<store::Busy>(), "{refusal:#}");
    }

    #[test]
    fn restricting_parent_preserves_owner_permissions_and_special_bits() -> Result<()> {
        let dir = tempfile::tempdir()?;
        for original in [0o777, 0o750, 0o705, 0o700, 0o500, 0o577, 0o1700, 0o1777] {
            fs::set_permissions(dir.path(), fs::Permissions::from_mode(original))?;
            make_user_accessible_only(&dir.path().join("socket"))?;
            let mode = fs::metadata(dir.path())?.permissions().mode() & 0o7777;
            assert_eq!(mode, original & !0o077);
            make_user_accessible_only(&dir.path().join("socket"))?;
            assert_eq!(
                fs::metadata(dir.path())?.permissions().mode() & 0o7777,
                mode
            );
        }
        Ok(())
    }

    #[test]
    fn restricting_parent_does_not_change_ancestor_permissions() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let parent = dir.path().join("sockets");
        fs::create_dir(&parent)?;
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o755))?;
        fs::set_permissions(&parent, fs::Permissions::from_mode(0o777))?;
        make_user_accessible_only(&parent.join("socket"))?;
        assert_eq!(fs::metadata(&parent)?.permissions().mode() & 0o777, 0o700);
        assert_eq!(
            fs::metadata(dir.path())?.permissions().mode() & 0o777,
            0o755
        );
        Ok(())
    }

    #[test]
    fn restricting_missing_parent_reports_its_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let parent = dir.path().join("missing");
        let error = make_user_accessible_only(&parent.join("socket"))
            .expect_err("a missing parent must fail");
        assert!(error.to_string().contains(&parent.display().to_string()));
        assert!(!parent.exists());
        Ok(())
    }

    #[test]
    fn restricting_root_socket_path_returns_error() {
        let error =
            make_user_accessible_only(Path::new("/")).expect_err("the root path has no parent");
        assert_eq!(
            error.to_string(),
            "The socket path should not be the root directory"
        );
    }
}
