// SPDX-License-Identifier: AGPL-3.0-or-later

// Random forwarded Git jobs through the real worker, queue and document actor: jobs that wait for
// the world to release them (a Git alias reading its stdin), that write a line into the shared
// file, that fail after starting, that are refused for their arguments, that panic, whose client
// disconnects while queued or running, and an editor that types throughout. The seed fixes the
// script; timing is real.
//
// Promises checked (docs/git-forwarding.md):
// - a client that stays gets exactly one final answer, and nothing after it;
// - jobs start in the order they were queued, one at a time: when a job starts, every job queued
//   before it that stayed has answered;
// - once everything is released the queue empties and the next command runs: no ending (success,
//   failure, panic, disconnect) stalls it or leaves file writes deferred;
// - the daemon writes nothing to the file while a job runs (a gated job compares the file with a
//   copy it took at its start);
// - a line Git wrote and a line typed meanwhile are both in the shared text and in the file,
//   once, and the file and the shared text agree.

use rand::{RngExt, SeedableRng, rngs::StdRng};

#[derive(Clone, Copy, Debug, PartialEq)]
enum JobKind {
    /// `status`: only reads.
    Read,
    /// Prints that it started, then waits for its stdin.
    Gate,
    /// Appends a line to the file, then like `Gate`.
    GateWrite,
    /// Fails after it was marked started.
    Fail,
    /// Refused for its arguments.
    BadArgs,
    /// The worker's task panics after the job was marked started.
    Panic,
}

#[expect(clippy::struct_excessive_bools)]
struct SimJob {
    seq: usize,
    kind: JobKind,
    token: String,
    /// `None` once the client disconnected.
    responses: Option<mpsc::Receiver<Response>>,
    writer: InputWriter,
    released: bool,
    started: bool,
    answer: Option<Response>,
    /// `Exit` was seen and the shared text checked for this job's line.
    merged: bool,
    /// The client left while the job was queued or running.
    left: bool,
}

struct JobWorld {
    rng: StdRng,
    root: tempfile::TempDir,
    handle: DocumentActorHandle,
    editor: tokio::io::Lines<tokio::io::BufReader<UnixStream>>,
    uri: String,
    jobs: Vec<SimJob>,
    typed: Vec<String>,
    violation: Option<String>,
}

impl JobWorld {
    async fn new(seed: u64) -> Result<Self> {
        let root = tempfile::tempdir()?;
        std::fs::create_dir(root.path().join(".teamtypev"))?;
        {
            // Not isolated from the machine: the daemon's `execute` clears `GIT_*` but runs Git with
            // the process's HOME, so the user's and the system's Git configuration, global ignore
            // and attributes are still read (the repository's own configuration, with the aliases
            // and the identity below, takes precedence). Only the template directory is not copied
            // into the new repository.
            let mut options = git2::RepositoryInitOptions::new();
            options.external_template(false);
            let mut config = git2::Repository::init_opts(root.path(), &options)?.config()?;
            // A gated job keeps a copy of the file once it started and compares the file with it
            // when released: the daemon writes nothing while the job runs.
            config.set_str(
                "alias.gate",
                concat!(
                    "!f() { cp text .git/snap-$1; printf \"start$1 \"; read r; ",
                    "if cmp -s text .git/snap-$1; then echo same; else echo changed; fi > .git/chk-$1; }; f"
                ),
            )?;
            config.set_str(
                "alias.gate-write",
                concat!(
                    "!f() { printf '%s\\n' \"$2\" >> text; cp text .git/snap-$1; printf \"start$1 \"; read r; ",
                    "if cmp -s text .git/snap-$1; then echo same; else echo changed; fi > .git/chk-$1; ",
                    "printf '%s\\n' \"$2-after\" >> text; }; f"
                ),
            )?;
            config.set_str("user.name", "world")?;
            config.set_str("user.email", "world@example.org")?;
        }
        std::fs::write(root.path().join("text"), "base\n")?;
        let app_config = crate::config::AppConfig {
            base_dir: root.path().to_path_buf(),
            ..Default::default()
        };
        let handle = DocumentActorHandle::new(&app_config, true, true).expect("starts");
        let (editor, uri) = test_editor(&handle, "text", "base\n").await?;
        start(handle.clone())?;
        Ok(Self {
            rng: StdRng::seed_from_u64(seed),
            root,
            handle,
            editor,
            uri,
            jobs: vec![],
            typed: vec![],
            violation: None,
        })
    }

    fn violate(&mut self, what: String) {
        self.violation.get_or_insert(what);
    }

    async fn enqueue(&mut self) -> Result<()> {
        let seq = self.jobs.len();
        let kind = [
            JobKind::Read,
            JobKind::Gate,
            JobKind::Gate,
            JobKind::GateWrite,
            JobKind::GateWrite,
            JobKind::Fail,
            JobKind::BadArgs,
            JobKind::Panic,
        ][self.rng.random_range(0..8)];
        let token = format!("g{seq}");
        let id = (1_000 + seq as u64) | if kind == JobKind::Panic { PANIC_BIT } else { 0 };
        let words: &[&str] = match kind {
            JobKind::Read => &["status"],
            JobKind::Fail | JobKind::Panic => &["commit", "--allow-empty", "-m", "x"],
            JobKind::Gate => &["gate", &seq.to_string()],
            JobKind::GateWrite => &["gate-write", &seq.to_string(), &token],
            JobKind::BadArgs => &["-c", "core.pager=sh", "status"],
        };
        let (input, writer) = Input::new()?;
        let (response, responses) = mpsc::channel(8);
        self.handle
            .git
            .enqueue(Job {
                request: Request {
                    id,
                    args: words.iter().map(|word| word.as_bytes().to_vec()).collect(),
                    cwd: if kind == JobKind::Fail {
                        b"no/such/dir".to_vec()
                    } else {
                        vec![]
                    },
                    heads: self.handle.git_heads().await,
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .await
            .with_context(|| format!("the queue stopped before job {seq} ({kind:?})"))?;
        self.jobs.push(SimJob {
            seq,
            kind,
            token,
            responses: Some(responses),
            writer,
            released: false,
            started: false,
            answer: None,
            merged: false,
            left: false,
        });
        Ok(())
    }

    /// Reads what the jobs answered so far.
    fn poll(&mut self) {
        let mut found = vec![];
        for job in &mut self.jobs {
            let Some(responses) = &mut job.responses else {
                continue;
            };
            while let Ok(response) = responses.try_recv() {
                if job.answer.is_some() {
                    found.push(format!("job {} got {response:?} after its answer", job.seq));
                }
                match response {
                    Response::Stdout(bytes) if String::from_utf8_lossy(&bytes).contains("start") => {
                        job.started = true;
                    }
                    Response::Exit(..) | Response::Error(_) => job.answer = Some(response),
                    _ => {}
                }
            }
        }
        for what in found {
            self.violate(what);
        }
    }

    /// When `Exit` arrives, what Git wrote is already in the shared text (`GitFinished` merged it
    /// before the answer), and nothing is deferred any more.
    async fn check_merged(&mut self) {
        let wrote: Vec<(usize, String)> = self
            .jobs
            .iter_mut()
            .filter(|job| {
                job.kind == JobKind::GateWrite
                    && !job.merged
                    && matches!(job.answer, Some(Response::Exit(0, _)))
            })
            .map(|job| {
                job.merged = true;
                (job.seq, job.token.clone())
            })
            .collect();
        if wrote.is_empty() {
            return;
        }
        let shared = match self.handle.content().await {
            Some(crate::document::Content::String(text)) => text,
            other => format!("{other:?}"),
        };
        for (seq, token) in wrote {
            if !shared.lines().any(|line| line == token) {
                self.violate(format!(
                    "job {seq} exited, but its line {token} is not in the shared text {shared:?}"
                ));
            }
        }
    }

    /// A job started: every job queued before it that stayed has answered.
    fn check_order(&mut self) {
        self.poll();
        let Some(started) = self.jobs.iter().filter(|job| job.started).map(|job| job.seq).max()
        else {
            return;
        };
        let unanswered: Vec<_> = self
            .jobs
            .iter()
            .filter(|job| job.seq < started && !job.left && job.answer.is_none())
            .map(|job| (job.seq, job.kind))
            .collect();
        if !unanswered.is_empty() {
            self.violate(format!(
                "job {started} started before {unanswered:?} answered"
            ));
        }
    }

    fn release(&mut self) -> Result<()> {
        let open: Vec<_> = (0..self.jobs.len())
            .filter(|&i| {
                matches!(self.jobs[i].kind, JobKind::Gate | JobKind::GateWrite)
                    && !self.jobs[i].released
            })
            .collect();
        if open.is_empty() {
            return Ok(());
        }
        let job = &mut self.jobs[open[self.rng.random_range(0..open.len())]];
        job.released = true;
        job.writer.write(b"go\n")?;
        job.writer.write(b"")
    }

    fn disconnect(&mut self) {
        let open: Vec<_> = (0..self.jobs.len())
            .filter(|&i| self.jobs[i].responses.is_some() && self.jobs[i].answer.is_none())
            .collect();
        if open.is_empty() {
            return;
        }
        let job = &mut self.jobs[open[self.rng.random_range(0..open.len())]];
        job.responses = None;
        job.left = true;
    }

    async fn type_line(&mut self) -> Result<()> {
        let token = format!("e{}", self.typed.len());
        let edited = test_editor_request(
            &self.handle,
            &mut self.editor,
            "edit",
            serde_json::json!({
                "uri": self.uri, "revision": 0,
                "delta": [{"range": {"start": {"line": 0, "character": 0},
                                     "end": {"line": 0, "character": 0}},
                           "replacement": format!("{token}\n")}],
            }),
        )
        .await?;
        if edited.get("error").is_some() {
            bail!("editor edit refused: {edited}");
        }
        self.typed.push(token);
        Ok(())
    }

    async fn step(&mut self) -> Result<()> {
        match self.rng.random_range(0..20) {
            0..=6 if self.jobs.len() < 12 => self.enqueue().await?,
            7..=10 => self.release()?,
            11..=13 => self.type_line().await?,
            14 => self.disconnect(),
            15 => {
                self.handle
                    .send_message(crate::daemon::DocMessage::RescanFiles)
                    .await;
            }
            _ => {
                let pause = self.rng.random_range(1..8);
                tokio::time::sleep(Duration::from_millis(pause)).await;
            }
        }
        self.check_order();
        self.check_merged().await;
        Ok(())
    }

    /// Releases everything and waits for every client that stayed to be answered.
    async fn settle(&mut self) -> Result<()> {
        for job in &mut self.jobs {
            if matches!(job.kind, JobKind::Gate | JobKind::GateWrite) && !job.released {
                job.released = true;
                job.writer.write(b"go\n")?;
                job.writer.write(b"")?;
            }
        }
        let started = std::time::Instant::now();
        loop {
            self.check_order();
            self.check_merged().await;
            let waiting: Vec<_> = self
                .jobs
                .iter()
                .filter(|job| job.responses.is_some() && job.answer.is_none())
                .map(|job| (job.seq, job.kind))
                .collect();
            if waiting.is_empty() {
                return Ok(());
            }
            if started.elapsed() > Duration::from_secs(30) {
                bail!("the queue stalled: no answer for {waiting:?}");
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
    }

    /// The final answers and files.
    async fn check_end(&mut self) -> Result<()> {
        for job in &self.jobs {
            let Some(answer) = &job.answer else {
                continue;
            };
            let fine = match job.kind {
                JobKind::Read | JobKind::Gate | JobKind::GateWrite => {
                    matches!(answer, Response::Exit(0, _))
                }
                JobKind::Fail | JobKind::Panic => matches!(answer, Response::Error(_)),
                JobKind::BadArgs => matches!(answer, Response::Exit(129, _)),
            };
            if !fine {
                self.violation.get_or_insert_with(|| format!(
                    "job {} ({:?}) answered {answer:?}",
                    job.seq, job.kind
                ));
            }
        }
        // The next command still runs, and the daemon defers nothing.
        let (input, mut writer) = Input::new()?;
        writer.write(b"")?;
        let (response, mut responses) = mpsc::channel(8);
        self.handle
            .git
            .enqueue(Job {
                request: Request {
                    id: 9_999,
                    args: vec![b"status".to_vec()],
                    cwd: vec![],
                    heads: self.handle.git_heads().await,
                    terminal: None,
                    identity: None,
                },
                response,
                input,
            })
            .await
            .context("the queue stopped")?;
        timeout(Duration::from_secs(10), async {
            while let Some(message) = responses.recv().await {
                match message {
                    Response::Exit(0, _) => return Ok(()),
                    Response::Error(error) => bail!("{error}"),
                    _ => {}
                }
            }
            bail!("no answer")
        })
        .await
        .context("the command after all jobs never ran")??;
        let heads = self.handle.git_heads().await;
        if !self.handle.git_started(heads, true).await? {
            bail!("Git is still marked running after every job ended");
        }
        self.handle.git_finished().await?;
        // Lines typed while Git ran are written once Git ended.
        let started = std::time::Instant::now();
        let (shared, disk) = loop {
            let shared = match self.handle.content().await {
                Some(crate::document::Content::String(text)) => text,
                other => bail!("shared content {other:?}"),
            };
            let disk = std::fs::read_to_string(self.root.path().join("text"))?;
            if shared == disk || started.elapsed() > Duration::from_secs(5) {
                break (shared, disk);
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        };
        if shared != disk {
            self.violate(format!("shared text {shared:?} != file {disk:?}"));
        }
        let lines: Vec<&str> = shared.lines().collect();
        let count = |token: &str| lines.iter().filter(|line| **line == token).count();
        for token in &self.typed {
            if count(token) != 1 {
                self.violation.get_or_insert_with(|| format!(
                    "typed line {token} is {} times in {shared:?}",
                    count(token)
                ));
            }
        }
        for job in &self.jobs {
            // A job that ran to its end saw the file as it was when it started.
            if matches!(job.kind, JobKind::Gate | JobKind::GateWrite)
                && matches!(job.answer, Some(Response::Exit(0, _)))
            {
                let checked = std::fs::read_to_string(
                    self.root.path().join(format!(".git/chk-{}", job.seq)),
                )?;
                if checked.trim() != "same" {
                    self.violation.get_or_insert_with(|| {
                        format!("the daemon wrote the file while job {} ran", job.seq)
                    });
                }
            }
            let wrote = job.kind == JobKind::GateWrite;
            // A job the client left may or may not have written; one that exited wrote both.
            let first = (count(&job.token), wrote && job.started);
            let after = (
                count(&format!("{}-after", job.token)),
                wrote && matches!(job.answer, Some(Response::Exit(0, _))),
            );
            for (n, required) in [first, after] {
                if (!wrote && n != 0) || n > 1 || (required && n != 1) {
                    self.violation.get_or_insert_with(|| {
                        format!(
                            "a line of job {} ({:?}, started {}) is {n} times in {shared:?}",
                            job.seq, job.kind, job.started
                        )
                    });
                }
            }
        }
        Ok(())
    }
}

async fn run_job_world(seed: u64, steps: usize) -> Result<(), String> {
    let mut world = JobWorld::new(seed).await.map_err(|e| format!("{e:#}"))?;
    for _ in 0..steps {
        if let Err(error) = world.step().await {
            return Err(format!("seed {seed}: {error:#}"));
        }
        if world.violation.is_some() {
            break;
        }
    }
    let result = match world.settle().await {
        Ok(()) => world.check_end().await,
        Err(error) => Err(error),
    };
    if let Err(error) = result {
        return Err(format!("seed {seed}: {error:#}\njobs: {:?}", world.jobs.iter().map(|job| (job.seq, job.kind, job.started, job.left, job.answer.is_some())).collect::<Vec<_>>()));
    }
    world
        .violation
        .map_or(Ok(()), |violation| Err(format!("seed {seed}: {violation}")))
}

#[tokio::test]
async fn random_forwarded_git_jobs_never_stall_the_queue_or_lose_a_line() {
    let n = std::env::var("RACE_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(6);
    for seed in 0..n {
        if let Err(error) = run_job_world(70_000 + seed, 40).await {
            panic!("{error}");
        }
    }
}
