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
    atomic::{AtomicU32, AtomicU64, Ordering},
};
use std::time::Duration;

use anyhow::{Context, Result, bail};
use serde::{Serialize, de::DeserializeOwned};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::net::{UnixListener, UnixStream};
use tokio::process::Command;
use tokio::sync::{broadcast, mpsc};
use tokio::time::timeout;

use crate::daemon::DocumentActorHandle;
use crate::git_queue::Running;
use tracing::warn;

use crate::perf;
use crate::wire::Terminal;
pub use crate::wire::{Request, Response};

#[path = "git_terminal.rs"]
mod terminal;

/// Test fault injection by bits of the job id: `execute` panics once Git is marked started...
#[cfg(test)]
const PANIC_BIT: u64 = 1 << 62;
/// ... or panics, or fails, after it spawned Git (see `fault_after_spawn`).
#[cfg(test)]
const PANIC_AFTER_SPAWN_BIT: u64 = 1 << 61;
#[cfg(test)]
const FAIL_AFTER_SPAWN_BIT: u64 = 1 << 60;

/// Test fault injection after Git was spawned: waits until the test's Git (an alias) wrote
/// `.git/hold-ready`, then panics or fails like the job id asks.
#[cfg(test)]
async fn fault_after_spawn(id: u64, root: &Path) -> Result<()> {
    if id & (PANIC_AFTER_SPAWN_BIT | FAIL_AFTER_SPAWN_BIT) == 0 {
        return Ok(());
    }
    timeout(Duration::from_secs(10), async {
        while !root.join(".git/hold-ready").exists() {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
    })
    .await?;
    if id & PANIC_AFTER_SPAWN_BIT != 0 {
        std::panic::panic_any("injected panic after Git was spawned");
    }
    bail!("injected failure after Git was spawned")
}

const MAX_FRAME: usize = 64 * 1024 * 1024;
const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
pub(crate) const OUTPUT_TIMEOUT: Duration = Duration::from_mins(3);
/// How long Git output may wait for a client that does not read before the output is dropped.
/// Git keeps running meanwhile: a stuck client must not keep file writes and other clients' Git
/// commands deferred.
#[cfg(not(test))]
const STALL_TIMEOUT: Duration = Duration::from_secs(5);
#[cfg(test)]
const STALL_TIMEOUT: Duration = Duration::from_millis(300);
pub(crate) const INPUT_CHUNK: usize = 16384;
/// How long a process group may take to end after SIGTERM, and after SIGKILL.
const GRACE: Duration = Duration::from_secs(2);

#[derive(Clone, Debug)]
pub struct Job {
    pub request: Request,
    pub response: mpsc::Sender<Response>,
    pub input: Input,
}

#[derive(Clone, Debug)]
pub struct Input {
    file: Arc<tempfile::NamedTempFile>,
    complete: tokio::sync::watch::Receiver<bool>,
}

pub struct InputWriter {
    file: std::fs::File,
    complete: tokio::sync::watch::Sender<bool>,
}

impl Input {
    pub fn new() -> Result<(Self, InputWriter)> {
        let file = Arc::new(tempfile::NamedTempFile::new()?);
        let (complete, receiver) = tokio::sync::watch::channel(false);
        let writer = InputWriter {
            file: file.reopen()?,
            complete,
        };
        Ok((
            Self {
                file,
                complete: receiver,
            },
            writer,
        ))
    }

    pub async fn reader(&self) -> Result<InputReader> {
        Ok(InputReader {
            file: tokio::fs::File::open(self.file.path()).await?,
            complete: self.complete.clone(),
        })
    }
}

impl InputWriter {
    pub fn write(&mut self, bytes: &[u8]) -> Result<()> {
        use std::io::Write;
        if bytes.len() > INPUT_CHUNK {
            bail!("Git stdin chunk exceeds 16 KiB");
        }
        self.file.write_all(bytes)?;
        self.complete.send_replace(bytes.is_empty());
        Ok(())
    }
}

pub struct InputReader {
    file: tokio::fs::File,
    complete: tokio::sync::watch::Receiver<bool>,
}

impl InputReader {
    pub async fn read(&mut self, bytes: &mut [u8]) -> Result<usize> {
        loop {
            let complete = *self.complete.borrow_and_update();
            let count = self.file.read(bytes).await?;
            if count != 0 || complete {
                return Ok(count);
            }
            self.complete
                .changed()
                .await
                .context("Git stdin upload cancelled")?;
        }
    }
}

#[derive(Clone)]
pub struct GitHandle {
    pub outgoing: broadcast::Sender<Job>,
    queue: Arc<std::sync::OnceLock<mpsc::Sender<Job>>>,
    next_id: Arc<AtomicU64>,
    policy: Arc<crate::git_identity::Policy>,
}

impl Default for GitHandle {
    fn default() -> Self {
        Self::new()
    }
}

impl GitHandle {
    pub fn new() -> Self {
        Self::with_policy(crate::git_identity::Policy::Off)
    }

    pub fn with_policy(policy: crate::git_identity::Policy) -> Self {
        Self {
            outgoing: broadcast::channel(32).0,
            queue: Arc::default(),
            next_id: Arc::default(),
            policy: Arc::new(policy),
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

/// Names that mark metadata: a path with such a component is never shared, and no editor may open
/// it. The one list, used by `excluded` and by the directory walk in `sandbox`.
pub const EXCLUDED_NAMES: [&str; 11] = [
    ".teamtypev",
    ".teamtype",
    ".teamtypeignore",
    ".ethersync",
    ".ethersyncignore",
    ".git",
    ".hg",
    ".jj",
    ".bzr",
    ".pijul",
    ".svn",
];

/// Paths that are never shared: metadata directories, and anything that is not a plain relative
/// path (peers choose document keys, so `..`, a root, or an empty key must not reach the disk).
pub fn excluded(path: &Path) -> bool {
    path.as_os_str().is_empty()
        || path.components().any(|component| {
            !matches!(component, std::path::Component::Normal(_))
                || EXCLUDED_NAMES
                    .iter()
                    .any(|name| component.as_os_str() == *name)
        })
}

/// The real Git, never our wrapper: in an activated shell `git` on the PATH is `teamtypev git`, so
/// running that from here would start itself without end.
fn git_program() -> Result<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .filter(|path| !path.ends_with(".teamtypev/bin") && !path.ends_with(".teamtype/bin"))
        .map(|path| path.join("git"))
        .filter_map(|path| path.canonicalize().ok())
        .find(|path| {
            std::fs::metadata(path)
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
        .context("Git is not installed on the sharer")
}

pub fn remove_old_hook(root: &Path) {
    let mut hooks = vec![root.join(".git/hooks/reference-transaction")];
    if let Ok(repo) = git2::Repository::open(root) {
        hooks.push(repo.path().join("hooks/reference-transaction"));
        if let Ok(config) = repo.config()
            && let Ok(path) = config.get_path("core.hooksPath")
        {
            hooks.push(root.join(path).join("reference-transaction"));
        }
    }
    for hook in hooks {
        if std::fs::read_to_string(&hook).is_ok_and(|text| text.contains("Installed by teamtypev"))
            && let Err(error) = std::fs::remove_file(&hook)
        {
            tracing::warn!(
                "Could not remove old TeamTypeV Git hook {}: {error}",
                hook.display()
            );
        }
    }
}

/// Unix limits the address passed to bind/connect. Keep the socket on the project's
/// filesystem for atomic publication, and keep the alias alive through the call.
fn socket_address(dir: &Path) -> Result<(PathBuf, Option<tempfile::TempDir>)> {
    use std::os::unix::net::SocketAddr;
    let path = dir.join("git.sock");
    if SocketAddr::from_pathname(&path).is_ok() {
        return Ok((path, None));
    }
    let temp = private_dir().tempdir()?;
    let link = temp.path().join("s");
    let short = link.join("git.sock");
    SocketAddr::from_pathname(&short).context("Choose a shorter TMPDIR for the Git socket")?;
    std::os::unix::fs::symlink(std::path::absolute(dir)?, link)?;
    Ok((short, Some(temp)))
}

fn private_dir() -> tempfile::Builder<'static, 'static> {
    let mut builder = tempfile::Builder::new();
    builder.permissions(std::fs::Permissions::from_mode(0o700));
    builder
}

async fn connect_socket(root: &Path) -> Result<UnixStream> {
    let (path, _alias) = socket_address(&root.join(".teamtypev"))?;
    UnixStream::connect(path)
        .await
        .context("TeamTypeV daemon is offline; start share or join before running Git")
}

fn bind_socket(root: &Path) -> Result<(UnixListener, std::fs::File)> {
    let socket = root.join(".teamtypev/git.sock");
    let lock = std::fs::File::create(socket.with_extension("lock"))?;
    lock.try_lock()
        .context("Another Git listener owns this shared directory")?;
    if socket.exists() {
        std::fs::remove_file(&socket)?;
    }
    let private = private_dir().tempdir_in(socket.parent().context("Missing socket directory")?)?;
    let private_socket = private.path().join("git.sock");
    let (address, _alias) = socket_address(private.path())?;
    let listener = UnixListener::bind(address)?;
    std::fs::set_permissions(&private_socket, std::fs::Permissions::from_mode(0o600))?;
    std::fs::rename(&private_socket, &socket)?;
    Ok((listener, lock))
}

pub fn start(handle: DocumentActorHandle) -> Result<()> {
    let (listener, lock) = bind_socket(handle.base_dir())?;
    if !handle.is_host() {
        install_wrapper(handle.base_dir())?;
    }
    let (queue, receiver) = mpsc::channel::<Job>(crate::git_queue::MAX_WAITING);
    handle
        .git
        .queue
        .set(queue)
        .map_err(|_| anyhow::anyhow!("Git listener already started"))?;
    let worker_handle = handle.clone();
    let supervisor_handle = handle.clone();
    let worker = tokio::spawn(work(worker_handle, receiver));
    // A panic in the worker itself (jobs run in their own tasks) would leave the daemon deferring
    // every file write for good.
    tokio::spawn(async move {
        if worker.await.is_err() {
            let _ = supervisor_handle.git_finished().await;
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

/// How a job ended, as far as the worker can tell.
enum Ending {
    Finished,
    Failed(anyhow::Error),
    /// `execute` panicked.
    Panicked,
    /// The runtime dropped the job's task: only at shutdown, when the worker goes too; the worker
    /// never aborts a task.
    Cancelled,
}

/// The worker: runs the jobs of `receiver` one at a time, in the order of `git_queue`. A job
/// whose client left before it started is skipped. Each job runs in its own task, so a panic ends
/// that job only.
async fn work(handle: DocumentActorHandle, mut receiver: mpsc::Receiver<Job>) {
    while let Some(first) = receiver.recv().await {
        let mut next = Some((first, Running::start()));
        while let Some((job, mut running)) = next.take() {
            if !job.response.is_closed() {
                run(&handle, &job, &mut running, &mut receiver).await;
            }
            next = running.ended();
        }
    }
}

/// Runs `job`; jobs that arrive meanwhile wait in `running` and learn what they wait for. When the
/// job does not finish, the files it deferred are reconciled and its client gets the error.
async fn run(
    handle: &DocumentActorHandle,
    job: &Job,
    running: &mut Running<Job>,
    receiver: &mut mpsc::Receiver<Job>,
) {
    let command = job
        .request
        .args
        .iter()
        .map(|arg| String::from_utf8_lossy(arg))
        .collect::<Vec<_>>()
        .join(" ");
    let job_timer = perf::timer("git.job");
    // The process group of the job's Git, once spawned: whatever way the task ends, the worker
    // stops the group before it releases the deferral and starts the next job.
    let group = Arc::new(AtomicU32::new(0));
    let mut task = tokio::spawn({
        let (handle, job, group) = (handle.clone(), job.clone(), group.clone());
        async move { Box::pin(execute(&handle, &job, &group)).await }
    });
    let ending = loop {
        tokio::select! {
            ended = &mut task => break match ended {
                Ok(Ok(())) => Ending::Finished,
                Ok(Err(error)) => Ending::Failed(error),
                Err(error) if error.is_panic() => Ending::Panicked,
                Err(_) => Ending::Cancelled,
            },
            Some(queued) = receiver.recv(), if running.has_room() => {
                let _ = queued.response.try_send(Response::Queued(command.clone()));
                if let Err(refused) = running.wait(queued) {
                    let _ = refused.response.try_send(Response::Error(
                        "Too many Git commands are waiting; try again".into(),
                    ));
                }
            }
        }
    };
    job_timer.done(&[("failed", u64::from(!matches!(ending, Ending::Finished)))]);
    let error = match ending {
        Ending::Finished => return,
        Ending::Failed(error) => error,
        Ending::Panicked => anyhow::anyhow!(
            "The Git command crashed inside the daemon; Git may have run. Check status before retrying"
        ),
        Ending::Cancelled => anyhow::anyhow!(
            "The Git command was cancelled when the daemon stopped; Git may have run. Check status before retrying"
        ),
    };
    stop_group(group.load(Ordering::SeqCst)).await;
    let error = match handle.git_finished().await {
        Ok(()) => error,
        Err(cleanup) => error.context(format!("Could not reconcile Git files: {cleanup:#}")),
    };
    let _ = timeout(
        CONNECT_TIMEOUT,
        job.response.send(Response::Error(format!("{error:#}"))),
    )
    .await;
}

// 🧑 "Is there a way to get git working directly by having something like a virtual environment?"
fn install_wrapper(root: &Path) -> Result<()> {
    let bin = root.join(".teamtypev/bin");
    std::fs::create_dir_all(&bin)?;
    let exe = wrapper_executable(&std::env::current_exe()?);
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
    let path = bin.to_str().context("Shared path is not UTF-8")?;
    std::fs::write(
        root.join(".teamtypev/activate"),
        include_str!("git_activate.sh")
            .replace("@BIN@", &format!("'{}'", path.replace('\'', "'\\''"))),
    )?;
    std::fs::write(
        root.join(".teamtypev/activate.fish"),
        include_str!("git_activate.fish").replace(
            "@BIN@",
            &format!("'{}'", path.replace('\\', "\\\\").replace('\'', "\\'")),
        ),
    )?;
    tracing::info!(
        "Git runs on the sharer. Use `teamtypev git ...`, or source {} (fish: activate.fish).",
        root.join(".teamtypev/activate").display()
    );
    Ok(())
}

fn wrapper_executable(path: &Path) -> PathBuf {
    PathBuf::from(OsString::from_vec(
        path.as_os_str()
            .as_bytes()
            .strip_suffix(b" (deleted)")
            .unwrap_or_else(|| path.as_os_str().as_bytes())
            .to_vec(),
    ))
}

async fn serve(mut socket: UnixStream, handle: DocumentActorHandle) -> Result<()> {
    let mut request: Request = read_frame(&mut socket).await?;
    let (input, mut input_writer) = Input::new()?;
    request.id = handle.git.next_id.fetch_add(1, Ordering::Relaxed);
    request.heads = handle.git_heads().await;
    if handle.is_host() {
        // The sharer's own commands run as the sharer.
        request.identity = None;
    }
    let (response, mut responses) = mpsc::channel(8);
    let job = Job {
        request,
        response,
        input,
    };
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
    let (mut reader, mut writer) = socket.into_split();
    let output = async {
        let first = timeout(CONNECT_TIMEOUT, responses.recv()).await;
        let response = match first {
        Ok(Some(response)) => response,
        _ => Response::Error("The sharer is offline or did not answer the Git request; it may have run. Check status before retrying".into()),
    };
        write_frame(&mut writer, &response).await?;
        if response.finished() {
            return Ok(());
        }
        loop {
            let Some(response) = responses.recv().await else {
                break;
            };
            if let Response::Exit(_, heads) = &response {
                let ready = timeout(CONNECT_TIMEOUT, async {
                    while !handle.git_ready(heads.clone()).await? {
                        tokio::time::sleep(Duration::from_millis(10)).await;
                    }
                    Ok::<(), anyhow::Error>(())
                })
                .await
                .context("Git finished but its file changes did not arrive")
                .and_then(|result| result);
                if let Err(error) = ready {
                    write_frame(
                        &mut writer,
                        &Response::Stderr(
                            format!("Warning: {error:#}; local files may still be synchronizing\n")
                                .into_bytes(),
                        ),
                    )
                    .await?;
                }
            }
            timeout(OUTPUT_TIMEOUT, write_frame(&mut writer, &response))
                .await
                .context("Git output was not consumed for three minutes")??;
            if response.finished() {
                return Ok(());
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
    };
    tokio::select! {
        result = async {
            receive_input(&mut reader, &mut input_writer).await?;
            reader.read_u8().await?;
            Ok(())
        } => result,
        result = output => result,
    }
}

// 🧑 "Maybe we just intercept all the git stuff and forward them to the server?"
async fn execute(handle: &DocumentActorHandle, job: &Job, group_pid: &AtomicU32) -> Result<()> {
    if let Err(error) = validate_args(&job.request.args) {
        job.response
            .send(Response::Stderr(format!("{error}\n").into_bytes()))
            .await?;
        job.response.send(Response::Exit(129, vec![])).await?;
        return Ok(());
    }
    if !handle.is_host() {
        bail!("Only the sharer executes Git");
    }
    let wait_timer = perf::timer("git.start_wait");
    timeout(CONNECT_TIMEOUT, async {
        let defer = !only_reads(&job.request.args);
        while !handle.git_started(job.request.heads.clone(), defer).await? {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        Ok::<(), anyhow::Error>(())
    })
    .await
    .context("The joiner's edits did not reach the sharer; Git was not run")??;
    wait_timer.done(&[]);
    #[cfg(test)]
    if job.request.id & PANIC_BIT != 0 {
        std::panic::panic_any("injected panic after Git started");
    }
    let root = handle.base_dir().canonicalize()?;
    remove_old_hook(&root);
    let repository = git2::Repository::open(&root)
        .context("The shared directory must have its own Git repository")?;
    if repository
        .workdir()
        .and_then(|path| path.canonicalize().ok())
        .as_ref()
        != Some(&root)
    {
        bail!("The shared directory must have its own Git repository");
    }
    let cwd = root
        .join(OsString::from_vec(job.request.cwd.clone()))
        .canonicalize().context("Git working directory does not exist on the sharer; empty directories are not synchronized")?;
    if !cwd.starts_with(&root) {
        bail!("Git working directory must be inside the shared directory");
    }
    if let Some(terminal) = &job.request.terminal {
        let code = terminal::execute(job, git_program()?, &root, &cwd, terminal, group_pid).await?;
        // Reaped: a later failure must not signal a group id that another process may get.
        group_pid.store(0, Ordering::SeqCst);
        handle.git_finished().await?;
        Output::new(&job.response)
            .finish(Response::Exit(code, handle.git_heads().await))
            .await?;
        return Ok(());
    }
    let mut command = group_command(git_program()?);
    for (key, _) in std::env::vars_os() {
        if key.as_bytes().starts_with(b"GIT_") {
            command.env_remove(key);
        }
    }
    match crate::git_identity::decide(&handle.git.policy, job.request.identity.as_ref()) {
        crate::git_identity::Decision::Use(who) => {
            command
                .env("GIT_AUTHOR_NAME", &who.name)
                .env("GIT_AUTHOR_EMAIL", &who.email)
                .env("GIT_COMMITTER_NAME", &who.name)
                .env("GIT_COMMITTER_EMAIL", &who.email);
        }
        crate::git_identity::Decision::Sharer => {}
        crate::git_identity::Decision::Refused(why) => {
            warn!("Git identity of a guest not used: {why}");
            if crate::git_identity::may_commit(&job.request.args) {
                let note = format!("teamtypev: committing as the sharer, because {why}.\n");
                let _ = job.response.send(Response::Stderr(note.into_bytes())).await;
            }
        }
    }
    let mut child = command
        .args(["--no-pager", "-c", "color.ui=false"])
        .args(job.request.args.iter().cloned().map(OsString::from_vec))
        .current_dir(cwd)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_CEILING_DIRECTORIES", root.parent().unwrap_or(&root))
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
        .spawn()
        .context("Could not start Git on the sharer")?;
    let pid = child.id().context("Missing Git PID")?;
    group_pid.store(pid, Ordering::SeqCst);
    let mut group = ProcessGroup {
        pid,
        terminating: false,
    };
    #[cfg(test)]
    fault_after_spawn(job.request.id, &root).await?;
    let mut stdin = child.stdin.take().context("Missing Git stdin")?;
    let mut input = job.input.reader().await?;
    let input_task = tokio::spawn(async move {
        let mut bytes = vec![0; INPUT_CHUNK];
        while let Ok(count) = input.read(&mut bytes).await {
            if count == 0 || stdin.write_all(&bytes[..count]).await.is_err() {
                break;
            }
        }
    });
    let mut stdout = child.stdout.take().context("Missing Git stdout")?;
    let mut stderr = child.stderr.take().context("Missing Git stderr")?;
    let marks_root = reports_paths(&job.request.args);
    let mut output = Output::new(&job.response);
    let mut out = [0; 16384];
    let mut err = [0; 16384];
    let (mut out_open, mut err_open) = (true, true);
    let mut status = None;
    let result = tokio::select! {
        result = async {
            while out_open || err_open {
                tokio::select! {
                    result = child.wait(), if status.is_none() => {
                        status = Some(result?);
                        group.terminate();
                    }
                    count = stdout.read(&mut out), if out_open => {
                        let count = count?;
                        out_open = count != 0;
                        if out_open {
                            let chunk = if marks_root {
                                replace_bytes(&out[..count], root.as_os_str().as_bytes(), ROOT_MARKER)
                            } else {
                                out[..count].to_vec()
                            };
                            output.send(Response::Stdout(chunk)).await?;
                        }
                    }
                    count = stderr.read(&mut err), if err_open => {
                        let count = count?;
                        err_open = count != 0;
                        if err_open {
                            output.send(Response::Stderr(err[..count].to_vec())).await?;
                        }
                    }
                }
            }
            if let Some(status) = status {
                Ok(status)
            } else {
                child.wait().await.map_err(anyhow::Error::from)
            }
        } => result,
        () = job.response.closed() => Err(anyhow::anyhow!("Git client disconnected")),
    };
    input_task.abort();
    group.terminate();
    let stopped = timeout(Duration::from_secs(2), async {
        loop {
            let _ = child.try_wait();
            if nix::sys::signal::killpg(nix::unistd::Pid::from_raw(group.pid as i32), None).is_err()
            {
                break;
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        }
    })
    .await;
    if stopped.is_err() {
        group.signal(nix::sys::signal::Signal::SIGKILL);
    }
    let _ = child.wait().await;
    group_pid.store(0, Ordering::SeqCst);
    let status = result?;
    handle.git_finished().await?;
    let heads = handle.git_heads().await;
    output
        .finish(Response::Exit(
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
            .find(|dir| dir.join(".teamtypev").is_dir())
            .context("No shared directory found; run inside it or use --directory")?
            .to_path_buf(),
    };
    let cwd = current
        .strip_prefix(&root)
        .unwrap_or_else(|_| Path::new(""));
    let mut socket = connect_socket(&root).await?;
    let request = Request {
        id: 0,
        args: args.into_iter().map(OsString::into_vec).collect(),
        cwd: cwd.as_os_str().as_bytes().to_vec(),
        heads: vec![],
        terminal: Terminal::detect()?,
        identity: git_program()
            .ok()
            .and_then(|git| crate::git_identity::from_local_git_config(&git, &current)),
    };
    let (started, running) = tokio::sync::watch::channel(false);
    let mut terminal = request
        .terminal
        .as_ref()
        .map(|_| terminal::Client::new(running))
        .transpose()?;
    write_frame(&mut socket, &request).await?;
    let (mut reader, mut writer) = socket.into_split();
    let input = async {
        if let Some(terminal) = &mut terminal {
            return terminal.input(&mut writer).await;
        } else if std::io::stdin().is_terminal() {
            write_frame(&mut writer, &Vec::<u8>::new()).await?;
        } else {
            let (sender, mut chunks) = mpsc::channel(1);
            std::thread::spawn(move || {
                use std::io::Read;
                loop {
                    let mut bytes = vec![0; INPUT_CHUNK];
                    let chunk = std::io::stdin().read(&mut bytes).map(|count| {
                        bytes.truncate(count);
                        bytes
                    });
                    let done = chunk.as_ref().map_or(true, Vec::is_empty);
                    if sender.blocking_send(chunk).is_err() || done {
                        break;
                    }
                }
            });
            while let Some(chunk) = chunks.recv().await {
                let bytes = chunk?;
                if write_frame(&mut writer, &bytes).await.is_err() || bytes.is_empty() {
                    break;
                }
            }
        }
        std::future::pending::<Result<i32>>().await
    };
    let output = async {
        let mut stdout = tokio::io::stdout();
        let mut stderr = tokio::io::stderr();
        loop {
            match read_frame(&mut reader)
                .await
                .context("Lost connection to the Git daemon")?
            {
                Response::Accepted => {}
                Response::Started => {
                    started.send_replace(true);
                }
                Response::Queued(command) => {
                    let newline = if request.terminal.is_some() {
                        "\r\n"
                    } else {
                        "\n"
                    };
                    stderr
                        .write_all(format!("Git queued behind: {command}{newline}").as_bytes())
                        .await?;
                    stderr.flush().await?;
                }
                Response::Stdout(bytes) => {
                    let bytes = if bytes.windows(ROOT_MARKER.len()).any(|w| w == ROOT_MARKER) {
                        replace_bytes(&bytes, ROOT_MARKER, root.as_os_str().as_bytes())
                    } else {
                        bytes
                    };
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
                    let bytes = if request.terminal.is_some() {
                        bytes
                            .split(|byte| *byte == b'\n')
                            .collect::<Vec<_>>()
                            .join(b"\r\n".as_slice())
                    } else {
                        bytes
                    };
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
    };
    tokio::select! {
        result = input => result,
        result = output => result,
    }
}

struct ProcessGroup {
    pid: u32,
    terminating: bool,
}

impl ProcessGroup {
    fn signal(&self, signal: nix::sys::signal::Signal) {
        let _ = nix::sys::signal::killpg(nix::unistd::Pid::from_raw(self.pid as i32), signal);
    }
    fn terminate(&mut self) {
        if self.terminating {
            return;
        }
        self.terminating = true;
        self.signal(nix::sys::signal::Signal::SIGTERM);
        let pid = self.pid;
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_secs(2)).await;
            let _ = nix::sys::signal::killpg(
                nix::unistd::Pid::from_raw(pid as i32),
                nix::sys::signal::Signal::SIGKILL,
            );
        });
    }
}

/// Stops what is left of the Git process group `pid` (0: none) of a job whose task ended without
/// doing it (a panic, an early error): SIGTERM, then SIGKILL, waiting up to `GRACE` after each, and
/// reaping the group leader, which only the dead task could wait for. Returns when no process of
/// the group is left, or after the bound.
async fn stop_group(pid: u32) {
    if pid == 0 {
        return;
    }
    let group = nix::unistd::Pid::from_raw(pid as i32);
    let gone = || {
        let _ = nix::sys::wait::waitpid(group, Some(nix::sys::wait::WaitPidFlag::WNOHANG));
        nix::sys::signal::killpg(group, None).is_err()
    };
    for signal in [
        nix::sys::signal::Signal::SIGTERM,
        nix::sys::signal::Signal::SIGKILL,
    ] {
        if gone() {
            return;
        }
        let _ = nix::sys::signal::killpg(group, signal);
        let ended = timeout(GRACE, async {
            while !gone() {
                tokio::time::sleep(Duration::from_millis(20)).await;
            }
        })
        .await;
        if ended.is_ok() {
            return;
        }
    }
    warn!("A Git process group survived SIGKILL; file writes are released anyway.");
}

impl Drop for ProcessGroup {
    fn drop(&mut self) {
        self.terminate();
    }
}

fn group_command(program: impl AsRef<std::ffi::OsStr>) -> Command {
    let mut command = Command::new(program);
    command.process_group(0);
    command
}

/// Sends Git output to one client without ever blocking Git on it for long. A client that does
/// not read for `STALL_TIMEOUT` loses output from then on (it gets a notice if it reads again),
/// and Git runs to completion.
pub(crate) struct Output<'a> {
    sender: &'a mpsc::Sender<Response>,
    dropped: bool,
}

impl<'a> Output<'a> {
    pub(crate) fn new(sender: &'a mpsc::Sender<Response>) -> Self {
        Self {
            sender,
            dropped: false,
        }
    }

    pub(crate) async fn send(&mut self, response: Response) -> Result<()> {
        if self.dropped {
            return match self.sender.try_send(response) {
                Ok(()) | Err(mpsc::error::TrySendError::Full(_)) => Ok(()),
                Err(mpsc::error::TrySendError::Closed(_)) => bail!("Git client disconnected"),
            };
        }
        if let Ok(result) = timeout(STALL_TIMEOUT, self.sender.send(response)).await {
            Ok(result?)
        } else {
            warn!("A Git client stopped reading output; dropping its output so Git can finish.");
            self.dropped = true;
            Ok(())
        }
    }

    /// Sends the final message, preceded by a notice if output was dropped.
    pub(crate) async fn finish(&mut self, response: Response) -> Result<()> {
        if self.dropped {
            let _ = self.sender.try_send(Response::Stderr(
                b"Warning: output was dropped because the client stopped reading it\n".to_vec(),
            ));
        }
        self.send(response).await
    }
}

#[cfg(test)]
async fn stream_input<R: AsyncRead + Unpin, W: AsyncWrite + Unpin + Send>(
    reader: &mut R,
    writer: &mut W,
) -> Result<()> {
    let mut bytes = vec![0; INPUT_CHUNK];
    loop {
        let count = reader.read(&mut bytes).await?;
        write_frame(writer, &bytes[..count].to_vec()).await?;
        if count == 0 {
            return Ok(());
        }
    }
}

async fn receive_input<R: AsyncRead + Unpin>(
    reader: &mut R,
    writer: &mut InputWriter,
) -> Result<()> {
    loop {
        let bytes: Vec<u8> = read_frame(reader).await?;
        writer.write(&bytes)?;
        if bytes.is_empty() {
            return Ok(());
        }
    }
}

/// Stands for the sharer's directory in the output of Git queries that report absolute paths
/// (`rev-parse --show-toplevel`, `--git-dir`): the client puts its own directory there, so tools
/// such as Diffview.nvim that start Git with that path as the working directory find it.
const ROOT_MARKER: &[u8] = b"\x1fTEAMTYPEV-ROOT\x1f";

/// `rev-parse` with an option that prints a directory of the repository.
fn reports_paths(args: &[Vec<u8>]) -> bool {
    let mut words = args.iter();
    let subcommand = loop {
        match words.next() {
            Some(arg) if arg.as_slice() == b"-c" => {
                words.next();
            }
            Some(arg) if arg.starts_with(b"-") => {}
            Some(arg) => break arg,
            None => return false,
        }
    };
    subcommand.as_slice() == b"rev-parse"
        && args.iter().any(|arg| {
            [
                b"--show-toplevel".as_slice(),
                b"--git-dir",
                b"--absolute-git-dir",
                b"--git-common-dir",
                b"--show-superproject-working-tree",
            ]
            .contains(&arg.as_slice())
        })
}

/// `bytes` with every `from` replaced by `to`.
fn replace_bytes(bytes: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len());
    let mut rest = bytes;
    while let Some(at) = rest.windows(from.len()).position(|window| window == from) {
        out.extend_from_slice(&rest[..at]);
        out.extend_from_slice(to);
        rest = &rest[at + from.len()..];
    }
    out.extend_from_slice(rest);
    out
}

/// Subcommands that only read the shared files.
const READ_ONLY: [&[u8]; 14] = [
    b"diff",
    b"log",
    b"show",
    b"status",
    b"blame",
    b"ls-files",
    b"ls-tree",
    b"rev-parse",
    b"rev-list",
    b"cat-file",
    b"shortlog",
    b"describe",
    b"grep",
    b"whatchanged",
];

/// Whether Git only reads the shared files: such a command (a diff in a pager can stay open for
/// hours) does not defer file writes, rescans or other people's commands. The allowlist is by the
/// subcommand; options that write a file or run a configured program on the command line are
/// excluded.
pub(crate) fn only_reads(args: &[Vec<u8>]) -> bool {
    let mut words = args.iter();
    let subcommand = loop {
        match words.next() {
            Some(arg) if arg.as_slice() == b"-c" => {
                words.next();
            }
            Some(arg) if arg.starts_with(b"-") => {}
            Some(arg) => break arg,
            None => return false,
        }
    };
    READ_ONLY.contains(&subcommand.as_slice())
        && !args.iter().any(|arg| {
            arg.starts_with(b"--output")
                || arg.starts_with(b"-O")
                || arg.starts_with(b"--open-files-in-pager")
                || arg.starts_with(b"--ext-diff")
                || arg.starts_with(b"--exec")
        })
}

/// Configuration that tools such as Diffview.nvim pass with `-c` on every command. Any other `-c`
/// is refused: it can name a program to run (`core.fsmonitor`, `core.pager`, aliases).
const HARMLESS_CONFIG: [&[u8]; 4] = [
    b"gc.auto=0",
    b"core.quotePath=false",
    b"core.quotePath=true",
    b"core.quotepath=false",
];

fn validate_args(args: &[Vec<u8>]) -> Result<()> {
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if !arg.starts_with(b"-") {
            return Ok(());
        }
        if arg.as_slice() == b"-c" {
            match args.next() {
                Some(setting) if HARMLESS_CONFIG.contains(&setting.as_slice()) => continue,
                _ => bail!(
                    "Git global option -c is only allowed for gc.auto=0 and core.quotePath when forwarding"
                ),
            }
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
            b"-h",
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

#[cfg(test)]
mod tests {
    #[test]
    fn every_excluded_name_is_excluded_anywhere_in_a_path() {
        for name in EXCLUDED_NAMES {
            assert!(excluded(Path::new(name)), "{name}");
            assert!(excluded(&Path::new("a").join(name).join("b")), "{name}");
        }
    }

    use super::*;
    use crate::peer::sync::{Connection, PeerMessage, SyncActor};
    use automerge::ChangeHash;
    include!("git_save_tests.rs");
    include!("git_job_world_tests.rs");

    struct SlowConnection {
        writer: tokio::net::unix::OwnedWriteHalf,
        received: mpsc::Receiver<PeerMessage>,
        reader_task: tokio::task::JoinHandle<()>,
    }

    impl SlowConnection {
        fn new(socket: UnixStream) -> Self {
            let (mut reader, writer) = socket.into_split();
            let (sender, received) = mpsc::channel(1);
            let reader_task = tokio::spawn(async move {
                while let Ok(message) = read_frame(&mut reader).await {
                    if sender.send(message).await.is_err() {
                        break;
                    }
                }
            });
            Self {
                writer,
                received,
                reader_task,
            }
        }
    }

    impl Drop for SlowConnection {
        fn drop(&mut self) {
            self.reader_task.abort();
        }
    }

    #[async_trait::async_trait]
    impl Connection<PeerMessage> for SlowConnection {
        async fn send(&mut self, message: PeerMessage) -> Result<()> {
            let bytes = postcard::to_allocvec(&message)?;
            tokio::time::sleep(Duration::from_micros(bytes.len() as u64)).await;
            write_frame(&mut self.writer, &message).await
        }

        async fn next(&mut self) -> Result<PeerMessage> {
            self.received.recv().await.context("Test peer disconnected")
        }
    }

    #[tokio::test]
    async fn disconnect_cancels_idle_stdin_upload() -> Result<()> {
        upload_cleanup(false).await
    }

    #[tokio::test]
    async fn exit_cancels_unacknowledged_stdin_upload() -> Result<()> {
        upload_cleanup(true).await
    }

    async fn upload_cleanup(exit: bool) -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            peer: Some(crate::config::Peer::SecretAddress(String::new())),
            ..Default::default()
        };
        let handle = DocumentActorHandle::new(&config, true, false, false);
        let (local, mut remote) = UnixStream::pair()?;
        let actor = tokio::spawn(
            SyncActor::new(handle.clone(), Box::new(SlowConnection::new(local)), true).run(),
        );
        assert!(matches!(
            read_frame(&mut remote).await?,
            PeerMessage::Hello(_)
        ));
        let (input, mut writer) = Input::new()?;
        let path = input.file.path().to_path_buf();
        if exit {
            writer.write(b"unacknowledged")?;
        }
        let (response, mut responses) = mpsc::channel(8);
        handle
            .git
            .outgoing
            .send(Job {
                request: Request {
                    id: 42,
                    args: vec![b"status".to_vec()],
                    cwd: vec![],
                    heads: vec![],
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .map_err(|_| anyhow::anyhow!("No sync subscriber"))?;
        let result = timeout(Duration::from_secs(3), async {
            loop {
                if matches!(read_frame(&mut remote).await?, PeerMessage::GitRequest(_)) {
                    break;
                }
            }
            write_frame(
                &mut remote,
                &PeerMessage::GitResponse(42, Response::Accepted),
            )
            .await?;
            assert!(matches!(responses.recv().await, Some(Response::Accepted)));
            if exit {
                loop {
                    if matches!(read_frame(&mut remote).await?, PeerMessage::GitInput(42, _)) {
                        break;
                    }
                }
                write_frame(
                    &mut remote,
                    &PeerMessage::GitResponse(42, Response::Exit(0, vec![])),
                )
                .await?;
                assert!(matches!(responses.recv().await, Some(Response::Exit(0, _))));
            } else {
                drop(remote);
            }
            assert!(responses.recv().await.is_none());
            while path.exists() {
                tokio::task::yield_now().await;
            }
            Ok::<(), anyhow::Error>(())
        })
        .await;
        actor.abort();
        result??;
        Ok(())
    }

    /// A client that stays connected but never reads Git's output must not keep Git running, and
    /// with it every file write and other client's command, deferred.
    #[tokio::test]
    async fn a_client_that_stops_reading_git_output_does_not_stall_git() -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        let repository = git2::Repository::init(root.path())?;
        std::fs::write(root.path().join("file"), "initial")?;
        // Output far larger than the response channel and the pipe buffers hold.
        let blob = repository.blob(&vec![b'x'; 8 * 1024 * 1024])?;
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            ..Default::default()
        };
        let host = DocumentActorHandle::new(&config, true, true, false);
        start(host.clone())?;
        let heads = host.git_heads().await;
        let (input, _input_writer) = Input::new()?;
        let (response, _unread_responses) = mpsc::channel(1);
        host.git
            .enqueue(Job {
                request: Request {
                    id: 987_656,
                    args: vec![
                        b"cat-file".to_vec(),
                        b"blob".to_vec(),
                        blob.to_string().into_bytes(),
                    ],
                    cwd: vec![],
                    heads: heads.clone(),
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .await?;
        // The channel holds one message and the client never reads: once the output is dropped
        // Git finishes and the deferral ends. (`git_started` is true only when no Git runs.)
        timeout(Duration::from_secs(20), async {
            tokio::time::sleep(Duration::from_secs(2)).await;
            while !host.git_started(heads.clone(), true).await.unwrap_or(false) {
                tokio::time::sleep(Duration::from_millis(50)).await;
            }
        })
        .await
        .context("Git stayed running behind a client that does not read")?;
        Ok(())
    }

    /// Every way out of `execute` after Git was marked started must end the deferral: here the
    /// working directory does not exist, so `execute` fails after `git_started` and the worker's
    /// error path has to call `git_finished`.
    #[tokio::test]
    async fn a_failing_git_job_does_not_leave_file_writes_deferred() -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        git2::Repository::init(root.path())?;
        std::fs::write(root.path().join("file"), "initial")?;
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            ..Default::default()
        };
        let host = DocumentActorHandle::new(&config, true, true, false);
        start(host.clone())?;
        let heads = host.git_heads().await;
        let (input, _input_writer) = Input::new()?;
        let (response, mut responses) = mpsc::channel(8);
        host.git
            .enqueue(Job {
                request: Request {
                    id: 987_655,
                    args: vec![b"status".to_vec()],
                    cwd: b"no/such/dir".to_vec(),
                    heads: heads.clone(),
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .await?;
        let mut failed = false;
        while let Some(message) = timeout(Duration::from_secs(5), responses.recv()).await? {
            if matches!(message, Response::Error(_)) {
                failed = true;
                break;
            }
        }
        assert!(failed, "the job should report an error");
        // `git_started` returns true only when no Git command is marked running.
        timeout(Duration::from_secs(5), async {
            while !host.git_started(heads.clone(), true).await.unwrap_or(false) {
                tokio::time::sleep(Duration::from_millis(20)).await;
            }
        })
        .await
        .context("git_running stayed set after the job failed")?;
        Ok(())
    }

    /// Runs `git commit` as a guest sending `identity` against a sharer with `policy`; returns
    /// the commit's `author <email> / committer <email>` and what Git printed on stderr.
    async fn guest_commit(
        policy: crate::git_identity::Policy,
        identity: Option<crate::git_identity::Identity>,
    ) -> Result<(String, String)> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        {
            let repository = git2::Repository::init(root.path())?;
            let mut repo_config = repository.config()?;
            repo_config.set_str("user.name", "Sharer")?;
            repo_config.set_str("user.email", "sharer@example.org")?;
        }
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            git_identities: policy,
            ..Default::default()
        };
        let host = DocumentActorHandle::new(&config, true, true, false);
        start(host.clone())?;
        let heads = host.git_heads().await;
        let (input, _input_writer) = Input::new()?;
        let (response, mut responses) = mpsc::channel(32);
        host.git
            .enqueue(Job {
                request: Request {
                    id: 987_700,
                    args: vec![
                        b"commit".to_vec(),
                        b"--allow-empty".to_vec(),
                        b"-m".to_vec(),
                        b"x".to_vec(),
                    ],
                    cwd: vec![],
                    heads,
                    terminal: None,
                    identity,
                },
                response,
                input,
            })
            .await?;
        let mut stderr = String::new();
        loop {
            match timeout(Duration::from_secs(20), responses.recv())
                .await?
                .context("no exit")?
            {
                Response::Stderr(bytes) => stderr += &String::from_utf8_lossy(&bytes),
                Response::Exit(0, _) => break,
                Response::Exit(code, _) => anyhow::bail!("git exited {code}: {stderr}"),
                Response::Error(e) => anyhow::bail!("{e}"),
                _ => {}
            }
        }
        let repository = git2::Repository::open(root.path())?;
        let commit = repository.head()?.peel_to_commit()?;
        let (author, committer) = (commit.author(), commit.committer());
        Ok((
            format!(
                "{} <{}> / {} <{}>",
                author.name().unwrap_or(""),
                author.email().unwrap_or(""),
                committer.name().unwrap_or(""),
                committer.email().unwrap_or("")
            ),
            stderr,
        ))
    }

    #[tokio::test]
    async fn guest_commits_use_the_guests_identity_only_when_the_sharer_allows_it() -> Result<()> {
        use crate::git_identity::{Identity, Policy};
        let ann = Identity {
            name: "Ann Lee".into(),
            email: "ann@example.org".into(),
        };
        let bo = Identity {
            name: "Bo".into(),
            email: "bo@example.org".into(),
        };
        let sharer = "Sharer <sharer@example.org> / Sharer <sharer@example.org>";
        let as_ann = "Ann Lee <ann@example.org> / Ann Lee <ann@example.org>";
        // Not allowed by default: the sharer's identity, with a note saying why.
        let (who, note) = guest_commit(Policy::Off, Some(ann.clone())).await?;
        assert_eq!(who, sharer);
        assert!(note.contains("committing as the sharer"), "{note}");
        // No identity sent: the sharer's, without a note.
        let (who, note) = guest_commit(Policy::Any, None).await?;
        assert_eq!((who.as_str(), note.as_str()), (sharer, ""));
        assert_eq!(
            guest_commit(Policy::Any, Some(ann.clone())).await?.0,
            as_ann
        );
        let only_ann = Policy::Allowed(vec![ann.clone()]);
        assert_eq!(
            guest_commit(only_ann.clone(), Some(ann.clone())).await?.0,
            as_ann
        );
        let (who, note) = guest_commit(only_ann, Some(bo)).await?;
        assert_eq!(who, sharer);
        assert!(note.contains("does not allow Bo"), "{note}");
        // A name that would add a header line is never used.
        let evil = Identity {
            name: "Ann\nauthor: Eve".into(),
            email: "ann@example.org".into(),
        };
        assert_eq!(guest_commit(Policy::Any, Some(evil)).await?.0, sharer);
        Ok(())
    }

    #[tokio::test]
    async fn a_panicking_git_worker_does_not_leave_file_writes_deferred() -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        git2::Repository::init(root.path())?;
        std::fs::write(root.path().join("file"), "initial")?;
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            ..Default::default()
        };
        let host = DocumentActorHandle::new(&config, true, true, false);
        start(host.clone())?;
        let heads = host.git_heads().await;
        let (input, _input_writer) = Input::new()?;
        let (response, mut crashed) = mpsc::channel(8);
        host.git
            .enqueue(Job {
                request: Request {
                    id: 0x000f_1206 | PANIC_BIT,
                    // Not a read-only command: it defers file writes.
                    args: ["commit", "--allow-empty", "-m", "x"]
                        .map(|arg| arg.as_bytes().to_vec())
                        .to_vec(),
                    cwd: vec![],
                    heads: heads.clone(),
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .await?;
        // The panic happens after `git_running` was set; the worker must clear it. The job's own
        // answer says it panicked.
        timeout(Duration::from_secs(5), async {
            while let Some(message) = crashed.recv().await {
                if let Response::Error(error) = message {
                    assert!(error.contains("crashed"), "{error}");
                    return;
                }
            }
            panic!("the panicking job got no answer");
        })
        .await
        .context("the panicking job was never answered")?;
        timeout(Duration::from_secs(5), async {
            while !host.git_started(heads.clone(), true).await.unwrap_or(false) {
                tokio::time::sleep(Duration::from_millis(20)).await;
            }
        })
        .await
        .context("git_running stayed set after the worker panicked")?;
        // The probe above took the deferral itself; a panic ends the job only, so the next
        // command runs.
        host.git_finished().await?;
        let (input, _input_writer) = Input::new()?;
        let (response, mut responses) = mpsc::channel(8);
        host.git
            .enqueue(Job {
                request: Request {
                    id: 987_653,
                    args: vec![b"status".to_vec()],
                    cwd: vec![],
                    heads: host.git_heads().await,
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .await
            .context("the queue died with the panicking job")?;
        timeout(Duration::from_secs(10), async {
            while let Some(message) = responses.recv().await {
                if matches!(message, Response::Exit(0, _)) {
                    return Ok(());
                }
                if let Response::Error(error) = message {
                    bail!("{error}");
                }
            }
            bail!("no exit")
        })
        .await
        .context("the command after the panicking one never ran")??;
        Ok(())
    }

    /// A job's task ends (panic or error) after Git was spawned, with a Git that ignores SIGTERM:
    /// the daemon releases the deferral, rereads the files and starts the next job only once the
    /// Git group is gone, never while it still runs in the repository.
    async fn group_outlives_task(id_bit: u64, terminal: bool) -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        {
            let mut options = git2::RepositoryInitOptions::new();
            options.external_template(false);
            let mut config = git2::Repository::init_opts(root.path(), &options)?.config()?;
            config.set_str(
                "alias.hold",
                "!f() { trap '' TERM HUP; echo $$ > .git/held.pid; touch .git/hold-ready; exec sleep 8; }; f",
            )?;
            config.set_str(
                "alias.mark",
                // A killed process whose parent is gone stays a zombie until init reaps it: that
                // is dead (`kill -0` would still succeed).
                concat!(
                    "!f() { s=$(ps -o stat= -p \"$(cat .git/held.pid)\" 2>/dev/null); ",
                    "case \"$s\" in ''|Z*) echo dead;; *) echo alive;; esac > .git/mark; }; f"
                ),
            )?;
        }
        std::fs::write(root.path().join("file"), "initial")?;
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            ..Default::default()
        };
        let host = DocumentActorHandle::new(&config, true, true, false);
        start(host.clone())?;
        let heads = host.git_heads().await;
        let mut jobs = vec![];
        for (id, command, terminal) in [
            (0x0bb8 | id_bit, "hold", terminal.then(Terminal::fixed)),
            (3_001, "mark", None),
        ] {
            let (input, mut writer) = Input::new()?;
            writer.write(b"")?;
            let (response, responses) = mpsc::channel(64);
            host.git
                .enqueue(Job {
                    request: Request {
                        id,
                        args: vec![command.as_bytes().to_vec()],
                        cwd: vec![],
                        heads: heads.clone(),
                        terminal,
                        identity: None,
                    },
                    response,
                    input,
                })
                .await?;
            jobs.push(responses);
        }
        let mut second = jobs.pop().context("two jobs")?;
        let mut first = jobs.pop().context("two jobs")?;
        timeout(Duration::from_secs(10), async {
            while !root.path().join(".git/hold-ready").exists() {
                tokio::time::sleep(Duration::from_millis(5)).await;
            }
        })
        .await
        .context("Git never started")?;
        let pid = std::fs::read_to_string(root.path().join(".git/held.pid"))?
            .trim()
            .parse::<i32>()?;
        let alive = || {
            let stat = std::process::Command::new("ps")
                .args(["-o", "stat=", "-p", &pid.to_string()])
                .output()
                .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_owned())
                .unwrap_or_default();
            !stat.is_empty() && !stat.starts_with('Z')
        };
        // Until the job is answered the group still runs, and the deferral must hold: a command
        // that only reads would start (return true) as soon as writes are no longer deferred.
        let answered = timeout(Duration::from_secs(30), async {
            loop {
                // Writes are released once the group is dead, which can happen between two
                // checks: only releasing them while it still runs is wrong.
                if host.git_started(heads.clone(), false).await? && alive() {
                    bail!(
                        "file writes were released while the Git group still ran (alive: {})",
                        alive()
                    );
                }
                match first.try_recv() {
                    Ok(Response::Error(error)) => return Ok(error),
                    Ok(_) | Err(mpsc::error::TryRecvError::Empty) => {}
                    Err(error) => bail!("{error}"),
                }
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
        })
        .await
        .context("the job was never answered")??;
        assert!(
            !alive(),
            "the job was answered while its Git still ran: {answered}"
        );
        timeout(Duration::from_secs(10), async {
            while let Some(message) = second.recv().await {
                if matches!(message, Response::Exit(0, _)) {
                    return;
                }
            }
        })
        .await
        .context("the next job never ran")?;
        assert_eq!(
            std::fs::read_to_string(root.path().join(".git/mark"))?.trim(),
            "dead",
            "the next job started while the first Git still ran"
        );
        Ok(())
    }

    #[tokio::test]
    async fn a_panic_after_git_spawned_waits_for_its_process_group() -> Result<()> {
        group_outlives_task(PANIC_AFTER_SPAWN_BIT, false).await
    }

    #[tokio::test]
    async fn an_early_error_after_git_spawned_waits_for_its_process_group() -> Result<()> {
        group_outlives_task(FAIL_AFTER_SPAWN_BIT, false).await
    }

    #[tokio::test]
    async fn a_panic_in_the_terminal_path_waits_for_its_process_group() -> Result<()> {
        group_outlives_task(PANIC_AFTER_SPAWN_BIT, true).await
    }

    #[tokio::test]
    async fn slow_stdin_upload_keeps_document_sync_responsive() -> Result<()> {
        let host_root = tempfile::tempdir()?;
        let join_root = tempfile::tempdir()?;
        for root in [host_root.path(), join_root.path()] {
            std::fs::create_dir(root.join(".teamtypev"))?;
        }
        git2::Repository::init(host_root.path())?;
        std::fs::write(host_root.path().join("file"), "initial")?;
        let host_config = crate::config::AppConfig {
            base_dir: host_root.path().to_path_buf(),
            ..Default::default()
        };
        let join_config = crate::config::AppConfig {
            base_dir: join_root.path().to_path_buf(),
            peer: Some(crate::config::Peer::SecretAddress(String::new())),
            ..Default::default()
        };
        let host = DocumentActorHandle::new(&host_config, true, true, false);
        let join = DocumentActorHandle::new(&join_config, true, false, false);
        let (mut editor, uri) = test_editor(&host, "file", "initial").await?;
        start(host.clone())?;
        let (a, b) = UnixStream::pair()?;
        let host_sync = tokio::spawn(
            SyncActor::new(host.clone(), Box::new(SlowConnection::new(a)), false).run(),
        );
        let join_sync = tokio::spawn(
            SyncActor::new(join.clone(), Box::new(SlowConnection::new(b)), true).run(),
        );
        timeout(Duration::from_secs(3), async {
            while std::fs::read(join_root.path().join("file")).ok().as_deref() != Some(b"initial") {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
        })
        .await?;
        let (mut socket, server) = UnixStream::pair()?;
        let serving = tokio::spawn(serve(server, join));
        write_frame(
            &mut socket,
            &Request {
                id: 0,
                args: vec![b"hash-object".to_vec(), b"--stdin".to_vec()],
                cwd: vec![],
                heads: vec![],
                terminal: None,
                identity: None,
            },
        )
        .await?;
        let input = vec![42; 8 * 1024 * 1024];
        stream_input(&mut input.as_slice(), &mut socket).await?;
        tokio::time::sleep(Duration::from_millis(100)).await;
        let edited = test_editor_request(
            &host,
            &mut editor,
            "edit",
            serde_json::json!({
                "uri": uri, "revision": 0, "delta": test_edit_delta("initial", "during upload")
            }),
        )
        .await?;
        assert!(edited.get("error").is_none(), "{edited}");
        timeout(Duration::from_secs(2), async {
            while std::fs::read(join_root.path().join("file")).ok().as_deref()
                != Some(b"during upload")
            {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
        })
        .await
        .context("Stdin upload blocked document synchronization")?;
        assert!(matches!(read_frame(&mut socket).await?, Response::Accepted));
        let started = tokio::time::Instant::now();
        let mut output = Vec::new();
        timeout(Duration::from_secs(20), async {
            loop {
                match read_frame(&mut socket).await? {
                    Response::Stdout(bytes) => output.extend(bytes),
                    Response::Exit(code, _) => {
                        assert_eq!(code, 0);
                        break;
                    }
                    Response::Error(error) => bail!("{error}"),
                    _ => {}
                }
            }
            Ok::<(), anyhow::Error>(())
        })
        .await??;
        assert!(started.elapsed() > Duration::from_secs(6));
        assert_eq!(
            String::from_utf8(output)?.trim(),
            git2::Oid::hash_object(git2::ObjectType::Blob, &input)?.to_string()
        );
        serving.await??;
        host_sync.abort();
        join_sync.abort();
        Ok(())
    }

    #[tokio::test]
    async fn stdin_waits_for_delayed_bytes_and_eof() -> Result<()> {
        let (mut producer, mut reader) = tokio::io::duplex(INPUT_CHUNK);
        let producing = tokio::spawn(async move {
            producer.write_all(b"before").await?;
            tokio::time::sleep(Duration::from_millis(250)).await;
            producer.write_all(b"after").await
        });
        let (mut writer, mut receiver) = tokio::io::duplex(INPUT_CHUNK);
        let sending = tokio::spawn(async move { stream_input(&mut reader, &mut writer).await });
        let (input, mut spool) = Input::new()?;
        receive_input(&mut receiver, &mut spool).await?;
        assert_eq!(std::fs::read(input.file.path())?, b"beforeafter");
        producing.await??;
        sending.await??;
        Ok(())
    }

    #[tokio::test]
    async fn cancellation_escalates_only_after_grace() -> Result<()> {
        let mut child = group_command("sh")
            .args(["-c", "trap '' TERM; echo ready; sleep 30"])
            .stdout(Stdio::piped())
            .spawn()?;
        let mut stdout = child.stdout.take().context("Missing test stdout")?;
        let mut ready = [0; 6];
        stdout.read_exact(&mut ready).await?;
        assert_eq!(&ready, b"ready\n");
        let group = ProcessGroup {
            pid: child.id().context("Missing test PID")?,
            terminating: false,
        };
        let started = tokio::time::Instant::now();
        drop(group);
        let status = timeout(Duration::from_secs(4), child.wait()).await??;
        assert_eq!(status.signal(), Some(9));
        assert!(started.elapsed() >= Duration::from_secs(2));
        Ok(())
    }

    #[tokio::test]
    async fn exit_barrier_delay_warns_and_preserves_git_exit_code() -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            peer: Some(crate::config::Peer::SecretAddress(String::new())),
            ..Default::default()
        };
        let handle = DocumentActorHandle::new(&config, true, false, false);
        let mut requests = handle.git.outgoing.subscribe();
        let (mut client, server) = UnixStream::pair()?;
        let serving = tokio::spawn(serve(server, handle));
        write_frame(
            &mut client,
            &Request {
                id: 0,
                args: vec![b"status".to_vec()],
                cwd: vec![],
                heads: vec![],
                terminal: None,
                identity: None,
            },
        )
        .await?;
        write_frame(&mut client, &Vec::<u8>::new()).await?;
        let job = requests.recv().await?;
        job.response.send(Response::Accepted).await?;
        job.response
            .send(Response::Exit(0, vec![ChangeHash([7; 32])]))
            .await?;
        assert!(matches!(read_frame(&mut client).await?, Response::Accepted));
        let response: Response =
            timeout(Duration::from_secs(12), read_frame(&mut client)).await??;
        assert!(
            matches!(response, Response::Stderr(bytes) if String::from_utf8_lossy(&bytes).contains("file changes did not arrive"))
        );
        assert!(matches!(
            read_frame(&mut client).await?,
            Response::Exit(0, _)
        ));
        serving.await??;
        Ok(())
    }

    #[test]
    fn upgraded_binary_path_and_help() {
        assert_eq!(
            wrapper_executable(Path::new("/bin/teamtypev (deleted)")),
            PathBuf::from("/bin/teamtypev")
        );
        assert!(validate_args(&[b"-h".to_vec()]).is_ok());
    }

    #[test]
    fn git_program_skips_both_projects_wrappers() -> Result<()> {
        if let Some(expected) = std::env::var_os("TEAMTYPEV_TEST_REAL_GIT") {
            assert_eq!(git_program()?, PathBuf::from(expected));
            let identity =
                crate::git_identity::from_local_git_config(&git_program()?, Path::new("/"));
            assert_eq!(identity.context("identity")?.name, "Ada");
            return Ok(());
        }
        let real_git = git_program()?;
        let root = tempfile::tempdir()?;
        let mut paths = Vec::new();
        for name in [".teamtype", ".teamtypev"] {
            let bin = root.path().join(name).join("bin");
            std::fs::create_dir_all(&bin)?;
            std::fs::write(bin.join("git"), "#!/bin/sh\nexit 1\n")?;
            std::fs::set_permissions(bin.join("git"), std::fs::Permissions::from_mode(0o755))?;
            paths.push(bin);
        }
        let config = root.path().join("gitconfig");
        std::fs::write(&config, "[user]\nname = Ada\nemail = ada@example.org\n")?;
        paths.push(real_git.parent().context("Git directory")?.to_path_buf());
        let status = std::process::Command::new(std::env::current_exe()?)
            .args([
                "--exact",
                "git_forward::tests::git_program_skips_both_projects_wrappers",
            ])
            .env("PATH", std::env::join_paths(paths)?)
            .env("TEAMTYPEV_TEST_REAL_GIT", real_git)
            .env("GIT_CONFIG_GLOBAL", config)
            .status()?;
        assert!(status.success());
        Ok(())
    }

    #[test]
    fn removes_hook_created_after_startup() -> Result<()> {
        let root = tempfile::tempdir()?;
        let repo = git2::Repository::init(root.path())?;
        remove_old_hook(root.path());
        let hook = repo.path().join("hooks/reference-transaction");
        std::fs::write(&hook, "# Installed by teamtype\nexit 1\n")?;
        remove_old_hook(root.path());
        assert!(hook.exists());
        std::fs::write(&hook, "# Installed by teamtypev\nexit 1\n")?;
        remove_old_hook(root.path());
        assert!(!hook.exists());
        std::fs::create_dir(root.path().join("custom-hooks"))?;
        repo.config()?.set_str("core.hooksPath", "custom-hooks")?;
        let custom = root.path().join("custom-hooks/reference-transaction");
        std::fs::write(&custom, "# Installed by teamtypev\n")?;
        remove_old_hook(root.path());
        assert!(!custom.exists());
        Ok(())
    }

    #[test]
    fn rejects_global_execution_and_location_options() {
        for option in [
            "-C",
            "-C/",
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
        for setting in [
            "core.fsmonitor=evil",
            "core.pager=evil",
            "alias.log=!evil",
            "gc.auto=1",
        ] {
            assert!(
                validate_args(&[b"-c".to_vec(), setting.into(), b"log".to_vec()]).is_err(),
                "{setting}"
            );
        }
        assert!(validate_args(&[b"-c".to_vec()]).is_err());
        assert!(
            validate_args(&[
                b"-P".to_vec(),
                b"-c".to_vec(),
                b"gc.auto=0".to_vec(),
                b"-c".to_vec(),
                b"core.quotePath=false".to_vec(),
                b"log".to_vec(),
            ])
            .is_ok()
        );
    }

    #[test]
    fn only_commands_that_read_files_do_not_defer_file_writes() {
        let a = |words: &[&str]| {
            words
                .iter()
                .map(|w| w.as_bytes().to_vec())
                .collect::<Vec<_>>()
        };
        assert!(only_reads(&a(&["diff"])));
        assert!(only_reads(&a(&["-P", "-c", "gc.auto=0", "log", "--stat"])));
        assert!(only_reads(&a(&["--no-pager", "status", "-s"])));
        for words in [
            &["checkout", "main"][..],
            &["commit", "-m", "x"],
            &["add", "-p"],
            &["diff", "--output=file"],
            &["log", "--output", "file"],
            &["grep", "-Oless", "x"],
            &["stash"],
            &["-c", "gc.auto=0"],
            &[],
        ] {
            assert!(!only_reads(&a(words)), "{words:?}");
        }
    }

    #[test]
    fn root_markers_replace_the_sharers_directory_in_path_queries() {
        let a = |words: &[&str]| {
            words
                .iter()
                .map(|w| w.as_bytes().to_vec())
                .collect::<Vec<_>>()
        };
        assert!(reports_paths(&a(&[
            "rev-parse",
            "--path-format=absolute",
            "--show-toplevel"
        ])));
        assert!(reports_paths(&a(&[
            "-P",
            "-c",
            "gc.auto=0",
            "rev-parse",
            "--git-dir"
        ])));
        assert!(!reports_paths(&a(&["rev-parse", "HEAD"])));
        assert!(!reports_paths(&a(&["log", "--git-dir"])));
        let sharer = b"/sharer/repo";
        let marked = replace_bytes(b"/sharer/repo\n/sharer/repo/.git\n", sharer, ROOT_MARKER);
        assert!(!marked.windows(sharer.len()).any(|w| w == sharer));
        assert_eq!(
            replace_bytes(&marked, ROOT_MARKER, b"/joiner"),
            b"/joiner\n/joiner/.git\n"
        );
    }

    /// Diffview.nvim starts Git with the reported top-level as its working directory; on a joiner
    /// that is the joiner's directory, not the sharer's, which may not exist there.
    #[tokio::test]
    async fn path_queries_report_the_requesters_directory() -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        git2::Repository::init(root.path())?;
        std::fs::write(root.path().join("file"), "initial")?;
        let config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            ..Default::default()
        };
        let host = DocumentActorHandle::new(&config, true, true, false);
        start(host.clone())?;
        let heads = host.git_heads().await;
        let (input, _input_writer) = Input::new()?;
        let (response, mut responses) = mpsc::channel(8);
        host.git
            .enqueue(Job {
                request: Request {
                    id: 987_657,
                    args: vec![b"rev-parse".to_vec(), b"--show-toplevel".to_vec()],
                    cwd: vec![],
                    heads,
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .await?;
        let mut stdout = vec![];
        while let Some(message) = timeout(Duration::from_secs(5), responses.recv()).await? {
            match message {
                Response::Stdout(bytes) => stdout.extend(bytes),
                Response::Exit(..) => break,
                _ => {}
            }
        }
        let root_bytes = root.path().canonicalize()?;
        assert!(
            !stdout
                .windows(root_bytes.as_os_str().len())
                .any(|w| w == root_bytes.as_os_str().as_bytes()),
            "the sharer's directory leaked: {:?}",
            String::from_utf8_lossy(&stdout)
        );
        assert_eq!(stdout, [ROOT_MARKER, b"\n"].concat());
        Ok(())
    }

    #[tokio::test]
    async fn git_socket_in_a_deep_project() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("a".repeat(120));
        std::fs::create_dir_all(root.join(".teamtypev"))?;
        let (_, alias) = socket_address(&root.join(".teamtypev"))?;
        let alias = alias.context("Expected a short alias")?;
        assert_eq!(alias.path().metadata()?.permissions().mode() & 0o077, 0);
        let (listener, _lock) = bind_socket(&root)?;
        assert!(bind_socket(&root).is_err());
        let _client = connect_socket(&root).await?;
        let offline = connect_socket(&root.join("missing")).await;
        assert!(offline.is_err_and(|error| error.to_string().contains("daemon is offline")));
        let _accepted = listener.accept().await?;
        Ok(())
    }

    #[tokio::test]
    async fn socket_is_private_and_cannot_be_stolen() -> Result<()> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        let (listener, lock) = bind_socket(root.path())?;
        let socket = root.path().join(".teamtypev/git.sock");
        assert_eq!(
            std::fs::metadata(&socket)?.permissions().mode() & 0o777,
            0o600
        );
        assert!(bind_socket(root.path()).is_err());
        let _client = UnixStream::connect(&socket).await?;
        let _accepted = listener.accept().await?;
        drop(listener);
        drop(lock);
        // A parallel test's fork can inherit the lock until its child completes exec.
        let _replacement = timeout(Duration::from_secs(2), async {
            loop {
                if let Ok(listener) = bind_socket(root.path()) {
                    break listener;
                }
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
        })
        .await?;
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[tokio::test]
    async fn socket_is_published_by_rename_after_permissions_are_set() -> Result<()> {
        use notify::Watcher;

        let root = tempfile::tempdir()?;
        let dir = root.path().join(".teamtypev");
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
