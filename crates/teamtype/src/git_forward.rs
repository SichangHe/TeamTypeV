// SPDX-FileCopyrightText: 2026 Sichang He
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Git executes only on the sharer, after the requesting peer's document changes arrive.

use std::ffi::OsString;
use std::io::IsTerminal;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
};
use std::time::Duration;

use anyhow::{Context, Result, bail};
use automerge::ChangeHash;
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::net::{UnixListener, UnixStream};
use tokio::process::Command;
use tokio::sync::{broadcast, mpsc};
use tokio::time::timeout;

use crate::daemon::DocumentActorHandle;

const MAX_FRAME: usize = 64 * 1024 * 1024;
const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
const RUN_TIMEOUT: Duration = Duration::from_mins(2);

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Request {
    pub id: u64,
    args: Vec<Vec<u8>>,
    cwd: Vec<u8>,
    stdin: Vec<u8>,
    pub heads: Vec<ChangeHash>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Response {
    Accepted,
    Stdout(Vec<u8>),
    Stderr(Vec<u8>),
    Exit(i32, Vec<ChangeHash>),
    Error(String),
}

impl Response {
    pub fn finished(&self) -> bool {
        matches!(self, Self::Exit(..) | Self::Error(_))
    }
}

#[derive(Clone, Debug)]
pub struct Job {
    pub request: Request,
    pub response: mpsc::Sender<Response>,
}

#[derive(Clone)]
pub struct GitHandle {
    pub outgoing: broadcast::Sender<Job>,
    queue: Arc<std::sync::OnceLock<mpsc::Sender<Job>>>,
    next_id: Arc<AtomicU64>,
}

impl Default for GitHandle {
    fn default() -> Self {
        Self::new()
    }
}

impl GitHandle {
    pub fn new() -> Self {
        Self {
            outgoing: broadcast::channel(32).0,
            queue: Arc::default(),
            next_id: Arc::default(),
        }
    }

    pub async fn enqueue(&self, job: Job) -> Result<()> {
        self.queue
            .get()
            .context("Git worker is not running")?
            .send(job)
            .await
            .context("Git worker stopped")
    }
}

pub fn excluded(path: &Path) -> bool {
    path.components().any(|component| {
        [".teamtype", ".git", ".hg", ".jj", ".bzr", ".pijul", ".svn"]
            .iter()
            .any(|name| component.as_os_str() == *name)
    })
}

fn git_program() -> Result<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .filter(|path| !path.ends_with(".teamtype/bin"))
        .map(|path| path.join("git"))
        .filter_map(|path| path.canonicalize().ok())
        .find(|path| {
            std::fs::metadata(path)
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
        .context("Git is not installed on the sharer")
}

pub fn remove_old_hook(root: &Path) {
    let Ok(git) = git_program() else { return };
    let output = std::process::Command::new(git)
        .current_dir(root)
        .args(["rev-parse", "--git-path", "hooks/reference-transaction"])
        .output();
    let mut hooks = vec![root.join(".git/hooks/reference-transaction")];
    if let Ok(output) = output
        && output.status.success()
    {
        hooks.push(
            root.join(OsString::from_vec(
                output
                    .stdout
                    .strip_suffix(b"\n")
                    .unwrap_or(&output.stdout)
                    .to_vec(),
            )),
        );
    }
    for hook in hooks {
        if std::fs::read_to_string(&hook).is_ok_and(|text| text.contains("Installed by teamtype"))
            && let Err(error) = std::fs::remove_file(&hook)
        {
            tracing::warn!(
                "Could not remove old Teamtype Git hook {}: {error}",
                hook.display()
            );
        }
    }
}

fn bind_socket(root: &Path) -> Result<(UnixListener, std::fs::File)> {
    let socket = root.join(".teamtype/git.sock");
    let lock = std::fs::File::create(socket.with_extension("lock"))?;
    lock.try_lock()
        .context("Another Git listener owns this shared directory")?;
    if socket.exists() {
        std::fs::remove_file(&socket)?;
    }
    let private = tempfile::tempdir_in(socket.parent().context("Missing socket directory")?)?;
    let private_socket = private.path().join("git.sock");
    let listener = UnixListener::bind(&private_socket)?;
    std::fs::set_permissions(&private_socket, std::fs::Permissions::from_mode(0o600))?;
    std::fs::rename(&private_socket, &socket)?;
    Ok((listener, lock))
}

pub fn start(handle: DocumentActorHandle) -> Result<()> {
    let (listener, lock) = bind_socket(handle.base_dir())?;
    if !handle.is_host() {
        install_wrapper(handle.base_dir())?;
    }
    let (queue, mut receiver) = mpsc::channel::<Job>(32);
    handle
        .git
        .queue
        .set(queue)
        .map_err(|_| anyhow::anyhow!("Git listener already started"))?;
    let worker_handle = handle.clone();
    tokio::spawn(async move {
        while let Some(job) = receiver.recv().await {
            if job.response.is_closed() {
                continue;
            }
            let result = timeout(RUN_TIMEOUT, async {
                tokio::select! {
                    result = Box::pin(execute(&worker_handle, &job)) => result,
                    () = job.response.closed() => bail!("Git client disconnected"),
                }
            })
            .await;
            if let Err(error) = result
                .context("Git exceeded the 120 second time limit")
                .and_then(|r| r)
            {
                worker_handle.git_finished().await;
                let _ = timeout(
                    CONNECT_TIMEOUT,
                    job.response.send(Response::Error(format!("{error:#}"))),
                )
                .await;
            }
        }
    });
    tokio::spawn(async move {
        let _lock = lock;
        while let Ok((socket, _)) = listener.accept().await {
            let handle = handle.clone();
            tokio::spawn(async move {
                if let Err(error) = serve(socket, handle).await {
                    tracing::debug!("Git client disconnected: {error:#}");
                }
            });
        }
    });
    Ok(())
}

fn install_wrapper(root: &Path) -> Result<()> {
    let bin = root.join(".teamtype/bin");
    std::fs::create_dir_all(&bin)?;
    let exe = std::env::current_exe()?;
    let quoted = exe
        .to_str()
        .context("Executable path is not UTF-8")?
        .replace('\'', "'\\''");
    let wrapper = bin.join("git");
    std::fs::write(
        &wrapper,
        format!("#!/bin/sh\nexec '{quoted}' git -- \"$@\"\n"),
    )?;
    std::fs::set_permissions(wrapper, std::fs::Permissions::from_mode(0o755))?;
    tracing::info!(
        "Git runs on the sharer. Use `teamtype git ...`, or add {} to PATH.",
        bin.display()
    );
    Ok(())
}

async fn serve(mut socket: UnixStream, handle: DocumentActorHandle) -> Result<()> {
    let mut request: Request = read_frame(&mut socket).await?;
    request.id = handle.git.next_id.fetch_add(1, Ordering::Relaxed);
    request.heads = handle.git_heads().await;
    let (response, mut responses) = mpsc::channel(8);
    let job = Job { request, response };
    if handle.is_host() {
        job.response.send(Response::Accepted).await?;
        handle.git.enqueue(job).await?;
    } else if handle.git.outgoing.send(job).is_err() {
        write_frame(
            &mut socket,
            &Response::Error("The sharer is offline; reconnect before running Git".into()),
        )
        .await?;
        return Ok(());
    }
    let first = timeout(CONNECT_TIMEOUT, responses.recv()).await;
    let response = match first {
        Ok(Some(response)) => response,
        _ => Response::Error("The sharer is offline or did not answer the Git request; it may have run. Check status before retrying".into()),
    };
    write_frame(&mut socket, &response).await?;
    if response.finished() {
        return Ok(());
    }
    let (mut reader, mut writer) = socket.into_split();
    loop {
        tokio::select! {
            response = responses.recv() => {
                let Some(response) = response else { break; };
                if let Response::Exit(_, heads) = &response {
                    timeout(CONNECT_TIMEOUT, async {
                        while !handle.git_ready(heads.clone()).await? {
                            tokio::time::sleep(Duration::from_millis(10)).await;
                        }
                        Ok::<(), anyhow::Error>(())
                    }).await.context("Git finished but its file changes did not arrive")??;
                }
                write_frame(&mut writer, &response).await?;
                if response.finished() { return Ok(()); }
            }
            _ = reader.read_u8() => return Ok(()),
        }
    }
    write_frame(
        &mut writer,
        &Response::Error(
            "Connection to the sharer was lost; Git may have run. Check status before retrying"
                .into(),
        ),
    )
    .await
}

// 🧑 "Maybe we just intercept all the git stuff and forward them to the server?"
async fn execute(handle: &DocumentActorHandle, job: &Job) -> Result<()> {
    validate_args(&job.request.args)?;
    if !handle.is_host() {
        bail!("Only the sharer executes Git");
    }
    timeout(CONNECT_TIMEOUT, async {
        while !handle.git_ready(job.request.heads.clone()).await? {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        Ok::<(), anyhow::Error>(())
    })
    .await
    .context("The joiner's edits did not reach the sharer; Git was not run")??;
    let root = handle.base_dir().canonicalize()?;
    let cwd = root
        .join(OsString::from_vec(job.request.cwd.clone()))
        .canonicalize().context("Git working directory does not exist on the sharer; empty directories are not synchronized")?;
    if !cwd.starts_with(&root) {
        bail!("Git working directory must be inside the shared directory");
    }
    let mut command = Command::new("setsid");
    command.arg("--").arg(git_program()?);
    for (key, _) in std::env::vars_os() {
        if key.as_bytes().starts_with(b"GIT_") {
            command.env_remove(key);
        }
    }
    let mut child = command
        .args(["--no-pager", "-c", "color.ui=false"])
        .args(job.request.args.iter().cloned().map(OsString::from_vec))
        .current_dir(cwd)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_ASKPASS", "false")
        .env("SSH_ASKPASS", "false")
        .env("SSH_ASKPASS_REQUIRE", "force")
        .env("GIT_SSH_COMMAND", "ssh -o BatchMode=yes")
        .env("GIT_EDITOR", "false")
        .env("GIT_SEQUENCE_EDITOR", "false")
        .env("GIT_PAGER", "cat")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true)
        .spawn()
        .context("Could not start Git on the sharer")?;
    let _group = ProcessGroup(child.id().context("Missing Git PID")?);
    let mut stdin = child.stdin.take().context("Missing Git stdin")?;
    let input = job.request.stdin.clone();
    let input_task = tokio::spawn(async move {
        let _ = stdin.write_all(&input).await;
    });
    let mut stdout = child.stdout.take().context("Missing Git stdout")?;
    let mut stderr = child.stderr.take().context("Missing Git stderr")?;
    let mut out = [0; 16384];
    let mut err = [0; 16384];
    let (mut out_open, mut err_open) = (true, true);
    let mut status = None;
    let drain = tokio::time::sleep(RUN_TIMEOUT);
    tokio::pin!(drain);
    while out_open || err_open {
        tokio::select! {
            result = child.wait(), if status.is_none() => {
                status = Some(result?);
                drain.as_mut().reset(tokio::time::Instant::now() + Duration::from_secs(1));
            }
            () = &mut drain, if status.is_some() => break,
            count = stdout.read(&mut out), if out_open => {
                let count = count?;
                out_open = count != 0;
                if out_open { job.response.send(Response::Stdout(out[..count].to_vec())).await?; }
            }
            count = stderr.read(&mut err), if err_open => {
                let count = count?;
                err_open = count != 0;
                if err_open { job.response.send(Response::Stderr(err[..count].to_vec())).await?; }
            }
        }
    }
    let status = if let Some(status) = status {
        status
    } else {
        child.wait().await?
    };
    input_task.abort();
    handle.git_finished().await;
    let heads = handle.git_heads().await;
    job.response
        .send(Response::Exit(
            status
                .code()
                .unwrap_or_else(|| 128 + status.signal().unwrap_or(1)),
            heads,
        ))
        .await?;
    Ok(())
}

async fn read_frame<R: AsyncRead + Unpin, T: DeserializeOwned>(reader: &mut R) -> Result<T> {
    let len = reader.read_u32().await? as usize;
    if len > MAX_FRAME {
        bail!("Git request exceeds 64 MiB");
    }
    let mut bytes = vec![0; len];
    reader.read_exact(&mut bytes).await?;
    Ok(postcard::from_bytes(&bytes)?)
}

async fn write_frame<W: AsyncWrite + Unpin + Send, T: Serialize + Sync>(
    writer: &mut W,
    value: &T,
) -> Result<()> {
    let bytes = postcard::to_allocvec(value)?;
    if bytes.len() > MAX_FRAME {
        bail!("Git request exceeds 64 MiB");
    }
    writer.write_u32(bytes.len() as u32).await?;
    writer.write_all(&bytes).await?;
    Ok(())
}

pub async fn client(directory: Option<&Path>, args: Vec<OsString>) -> Result<i32> {
    let current = std::env::current_dir()?;
    let root = match directory {
        Some(directory) => directory.canonicalize()?,
        None => current
            .ancestors()
            .find(|dir| dir.join(".teamtype").is_dir())
            .context("No shared directory found; run inside it or use --directory")?
            .to_path_buf(),
    };
    let cwd = current
        .strip_prefix(&root)
        .unwrap_or_else(|_| Path::new(""));
    let mut socket = UnixStream::connect(root.join(".teamtype/git.sock"))
        .await
        .context("Teamtype daemon is offline; start share or join before running Git")?;
    let mut input = Vec::new();
    if needs_stdin(&args) && !std::io::stdin().is_terminal() {
        tokio::io::stdin()
            .take(MAX_FRAME as u64 + 1)
            .read_to_end(&mut input)
            .await?;
    }
    let request = Request {
        id: 0,
        args: args.into_iter().map(OsString::into_vec).collect(),
        cwd: cwd.as_os_str().as_bytes().to_vec(),
        stdin: input,
        heads: vec![],
    };
    write_frame(&mut socket, &request).await?;
    let mut stdout = tokio::io::stdout();
    let mut stderr = tokio::io::stderr();
    loop {
        match read_frame(&mut socket)
            .await
            .context("Lost connection to the Git daemon")?
        {
            Response::Accepted => {}
            Response::Stdout(bytes) => {
                if let Err(error) = async {
                    stdout.write_all(&bytes).await?;
                    stdout.flush().await
                }
                .await
                {
                    if error.kind() == std::io::ErrorKind::BrokenPipe {
                        return Ok(141);
                    }
                    return Err(error.into());
                }
            }
            Response::Stderr(bytes) => {
                if let Err(error) = async {
                    stderr.write_all(&bytes).await?;
                    stderr.flush().await
                }
                .await
                {
                    if error.kind() == std::io::ErrorKind::BrokenPipe {
                        return Ok(141);
                    }
                    return Err(error.into());
                }
            }
            Response::Exit(code, _) => return Ok(code),
            Response::Error(error) => bail!("{error}"),
        }
    }
}

struct ProcessGroup(u32);

impl Drop for ProcessGroup {
    fn drop(&mut self) {
        let _ = nix::sys::signal::killpg(
            nix::unistd::Pid::from_raw(self.0 as i32),
            nix::sys::signal::Signal::SIGKILL,
        );
    }
}

fn validate_args(args: &[Vec<u8>]) -> Result<()> {
    for arg in args {
        if !arg.starts_with(b"-") {
            return Ok(());
        }
        if ![
            b"--no-pager".as_slice(),
            b"--paginate",
            b"-p",
            b"-P",
            b"--no-optional-locks",
            b"--no-replace-objects",
            b"--literal-pathspecs",
            b"--glob-pathspecs",
            b"--noglob-pathspecs",
            b"--icase-pathspecs",
            b"--version",
            b"--help",
        ]
        .contains(&arg.as_slice())
        {
            bail!(
                "Git global option {} is not allowed when forwarding",
                String::from_utf8_lossy(arg)
            );
        }
    }
    Ok(())
}

fn needs_stdin(args: &[OsString]) -> bool {
    args.iter().any(|arg| {
        [
            b"--stdin".as_slice(),
            b"--batch",
            b"--batch-check",
            b"--batch-command",
            b"--pathspec-from-file=-",
            b"--file=-",
            b"-F-",
        ]
        .contains(&arg.as_bytes())
            || arg.as_bytes().starts_with(b"--stdin=")
    }) || args
        .windows(2)
        .any(|pair| [b"-F".as_slice(), b"--file"].contains(&pair[0].as_bytes()) && pair[1] == "-")
        || args
            .iter()
            .find(|arg| !arg.as_bytes().starts_with(b"-"))
            .is_some_and(|arg| {
                [
                    b"apply".as_slice(),
                    b"am",
                    b"fast-import",
                    b"index-pack",
                    b"unpack-objects",
                    b"credential",
                ]
                .contains(&arg.as_bytes())
            })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_global_execution_and_location_options() {
        for option in [
            "-C",
            "-C/",
            "-c",
            "-ccore.fsmonitor=evil",
            "--git-dir=/",
            "--work-tree=/",
            "--exec-path=/",
            "--namespace=x",
            "--config-env=x=y",
            "--super-prefix=x",
            "--bare",
        ] {
            assert!(
                validate_args(&[option.as_bytes().to_vec(), b"status".to_vec()]).is_err(),
                "{option}"
            );
        }
        assert!(validate_args(&[b"--no-pager".to_vec(), b"log".to_vec(), b"-c".to_vec()]).is_ok());
    }

    #[tokio::test]
    async fn socket_is_private_and_cannot_be_stolen() -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtype"))?;
        let (listener, lock) = bind_socket(root.path())?;
        let socket = root.path().join(".teamtype/git.sock");
        assert_eq!(
            std::fs::metadata(&socket)?.permissions().mode() & 0o777,
            0o600
        );
        assert!(bind_socket(root.path()).is_err());
        let _client = UnixStream::connect(&socket).await?;
        let _accepted = listener.accept().await?;
        drop(listener);
        drop(lock);
        let _replacement = bind_socket(root.path())?;
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[tokio::test]
    async fn socket_is_published_by_rename_after_permissions_are_set() -> Result<()> {
        use notify::Watcher;

        let root = tempfile::tempdir()?;
        let dir = root.path().join(".teamtype");
        std::fs::create_dir(&dir)?;
        let (events, received) = std::sync::mpsc::channel();
        let mut watcher = notify::recommended_watcher(move |event| {
            let _ = events.send(event);
        })?;
        watcher.watch(&dir, notify::RecursiveMode::NonRecursive)?;
        let _listener = bind_socket(root.path())?;
        let socket = dir.join("git.sock");
        loop {
            let event = received.recv_timeout(Duration::from_secs(2))??;
            if event.paths.contains(&socket) {
                assert!(
                    matches!(
                        event.kind,
                        notify::EventKind::Modify(notify::event::ModifyKind::Name(_))
                    ),
                    "Socket became visible before publication: {event:?}"
                );
                assert_eq!(
                    std::fs::metadata(socket)?.permissions().mode() & 0o777,
                    0o600
                );
                break;
            }
        }
        Ok(())
    }
}
