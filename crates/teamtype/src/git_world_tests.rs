// SPDX-License-Identifier: AGPL-3.0-or-later

// Forwarded Git commands, as the sharer's worker drives its document actor, in the random world
// of this module's `World`: real Git changes the sharer's directory (checkout, stash, reset,
// commit, merge, rebase, pull with autostash...) while editors type, peers sync, other programs
// write, watcher events arrive late, requesters disconnect and daemons are killed and restarted.
//
// A job asks the actor as `git_forward::execute` does: `GitHeads` at the requester, then
// `GitStarted` until the sharer has those heads, Git's commands at moments of the world's
// choosing inside the window, then `GitFinished`. Each token is a line of its own, so Git's
// merges never split one.
//
// Promises checked (docs/git-forwarding.md):
// - at every moment of a deferring job, nothing but Git and the world's outside writers changes
//   the sharer's file (the actor defers its writes), and the actor defers exactly while such a
//   job runs: no ending leaves writes deferred;
// - when Git starts, the file holds the shared text, which includes everything the requester had
//   when it asked;
// - when the job ends, the file is the shared text again, and holds what Git left;
// - no token is lost or repeated in the end, except one that Git itself took off the disk;
// - every peer ends with the same text and file.

/// The upstream branches: `origin` has a commit with a new token on one of them from time to time.
const GIT_BRANCHES: [&str; 3] = ["main", "side", "other"];

/// Runs real Git in `dir`; whether it succeeded and what it printed. `home` is an empty directory
/// that serves as `HOME` and `XDG_CONFIG_HOME`: `GIT_CONFIG_GLOBAL` does not cover the global
/// ignore and attributes files, and the template directory is cut off by `--template=` on `init`
/// and `clone`, so nothing of the developer's machine reaches the world.
#[expect(clippy::disallowed_methods, reason = "a test starts programs itself")]
fn run_git(home: &Path, dir: &Path, args: &[&str]) -> (bool, String) {
    let mut command = std::process::Command::new("git");
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("GIT_") {
            command.env_remove(key);
        }
    }
    let output = command
        .args(args)
        .current_dir(dir)
        .env("HOME", home)
        .env("XDG_CONFIG_HOME", home)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_SYSTEM", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_AUTHOR_NAME", "world")
        .env("GIT_AUTHOR_EMAIL", "world@example.org")
        .env("GIT_COMMITTER_NAME", "world")
        .env("GIT_COMMITTER_EMAIL", "world@example.org")
        .env("GIT_EDITOR", "true")
        .env("GIT_MERGE_AUTOEDIT", "no")
        .env("GIT_TERMINAL_PROMPT", "0")
        .stdin(std::process::Stdio::null())
        .output()
        .expect("git runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.success(), text)
}

fn git_ok(home: &Path, dir: &Path, args: &[&str]) {
    let (ok, text) = run_git(home, dir, args);
    assert!(ok, "git {args:?} in the world's setup failed: {text}");
}

/// The tokens (see `Tokens::fresh`) of a file, with how often each occurs.
fn tokens_of(bytes: Option<&[u8]>) -> HashMap<char, usize> {
    let mut counts = HashMap::new();
    for token in String::from_utf8_lossy(bytes.unwrap_or_default())
        .chars()
        .filter(|c| ('\u{4E00}'..'\u{A000}').contains(c))
    {
        *counts.entry(token).or_insert(0) += 1;
    }
    counts
}

/// One forwarded Git command: what its requester knew when it asked, and what Git runs.
struct GitJob {
    requester: usize,
    heads: Vec<ChangeHash>,
    /// The tokens in the requester's shared text when it asked.
    known: HashSet<char>,
    /// Git invocations, run one by one inside the window (a job of several is an alias).
    commands: VecDeque<Vec<String>>,
    /// Whether the actor defers writes while it runs (`git_forward::only_reads` says no for
    /// commands that only read).
    defer: bool,
    /// Attempts to start that found the sharer without the requester's heads.
    waited: u32,
}

/// The time between `GitStarted` and `GitFinished` of the job at the front of the queue.
struct Window {
    /// The sharer's file as Git or the world last left it.
    disk: Option<Vec<u8>>,
}

struct GitWorld {
    world: World,
    /// The repository `origin` of the sharer's.
    upstream: TempDir,
    jobs: VecDeque<GitJob>,
    window: Option<Window>,
    /// Requesters that wait for the sharer's heads at the end of a job: peer, heads.
    barriers: Vec<(usize, Vec<ChangeHash>)>,
    /// Tokens that Git took off the disk and did not bring back: allowed to be gone in the end.
    removed: HashSet<char>,
    /// Tokens that Git itself wrote more than once (conflict markers): not checked.
    exempt: HashSet<char>,
    seen_restarts: Vec<u32>,
    /// Whether the trace also keeps what Git said when it failed.
    verbose: bool,
    /// Changes of the disk fail or crash the daemon at random: its file may then lag behind the
    /// shared text until the next rescan.
    io_faults: bool,
    /// Git may delete the file (`rm`, reverting the commit that added it).
    deletions: bool,
    /// What the commands did, per kind: guards against a world whose commands all fail.
    stats: GitStats,
}

/// Per kind of command (`merge`, `stash pop`, ...): how often it ran, succeeded and changed the file.
type GitStats = std::collections::BTreeMap<String, [u32; 3]>;

/// The kind of a command: its name and, for the commands with several, the sub-command.
fn command_kind(args: &[String]) -> String {
    match args.get(1).map(String::as_str) {
        Some(sub @ ("pop" | "apply" | "--abort")) => format!("{} {sub}", args[0]),
        _ => args[0].clone(),
    }
}

impl GitWorld {
    async fn new(seed: u64, peers: usize, persist: bool, io_faults: bool) -> Self {
        let mut world = World::with(seed, peers, "a", true, persist).await;
        world.io_faults = io_faults;
        world.disk_writes = true;
        world.line_tokens = true;
        world.tokens = Some(Tokens::default());
        let host = world.peers[0].dir.path().to_path_buf();
        let upstream = tempdir().expect("tempdir");
        let home = upstream.path().join("home");
        std::fs::create_dir(&home).expect("create home");
        git_ok(&home, &host, &["init", "-q", "--template="]);
        git_ok(&home, &host, &["checkout", "-q", "-b", "main"]);
        let exclude = host.join(".git/info/exclude");
        std::fs::create_dir_all(exclude.parent().expect("has a parent")).expect("create info");
        std::fs::write(&exclude, ".teamtypev\n").expect("write exclude");
        git_ok(&home, &host, &["add", "a"]);
        git_ok(&home, &host, &["commit", "-q", "-m", "base"]);
        // No command can then go back to a history without the file (`reset --hard HEAD~1`,
        // `revert HEAD`): Git never deletes it.
        git_ok(&home, &host, &["commit", "-q", "--allow-empty", "-m", "base 2"]);
        let clone = upstream.path().join("up");
        git_ok(
            &home,
            upstream.path(),
            &["clone", "-q", "--template=", host.to_str().expect("utf-8 path"), "up"],
        );
        for branch in &GIT_BRANCHES[1..] {
            git_ok(&home, &clone, &["branch", branch]);
        }
        git_ok(
            &home,
            &host,
            &["remote", "add", "origin", clone.to_str().expect("utf-8 path")],
        );
        git_ok(&home, &host, &["fetch", "-q", "origin"]);
        let n = world.peers.len();
        for p in 0..n {
            world.open_editor(p, 0);
        }
        Self {
            world,
            upstream,
            jobs: VecDeque::new(),
            window: None,
            barriers: vec![],
            removed: HashSet::new(),
            exempt: HashSet::new(),
            stats: GitStats::new(),
            seen_restarts: vec![0; n],
            verbose: true,
            io_faults,
            deletions: false,
        }
    }

    fn host_file(&self) -> PathBuf {
        self.world.peers[0].dir.path().join("a")
    }

    fn host_disk(&self) -> Option<Vec<u8>> {
        std::fs::read(self.host_file()).ok()
    }

    /// Sends the host actor (or another's) a message and waits for its answer.
    async fn ask<T>(
        &mut self,
        p: usize,
        message: impl FnOnce(oneshot::Sender<T>) -> DocMessage,
    ) -> Option<T> {
        let (tx, rx) = oneshot::channel();
        self.world.peers[p].actor.handle(message(tx));
        // The answer waits until the files are quiet, at most `MAX_WAIT`.
        self.world.peers[p].actor.settle();
        rx.await.ok()
    }

    fn shared_tokens(&mut self, p: usize) -> HashSet<char> {
        let text = self.world.text_with_conflict_copies(p).unwrap_or_default();
        tokens_of(Some(text.as_bytes())).into_keys().collect()
    }

    fn note(&mut self, line: String) {
        self.world.trace.push(line);
    }

    /// An empty directory: `HOME` of every Git command of the world.
    fn home(&self) -> PathBuf {
        self.upstream.path().join("home")
    }

    /// A commit on a random upstream branch that adds a token on a line of its own.
    fn upstream_commit(&mut self) {
        let clone = self.upstream.path().join("up");
        let home = self.home();
        let branch = GIT_BRANCHES[self.world.rng.random_range(0..GIT_BRANCHES.len())];
        git_ok(&home, &clone, &["checkout", "-q", branch]);
        let old = std::fs::read_to_string(clone.join("a")).unwrap_or_default();
        let mut lines: Vec<&str> = old.lines().collect();
        let at = self.world.rng.random_range(0..=lines.len());
        // Registered once it reaches the sharer's disk.
        let token = self.world.tokens.as_mut().map(|tokens| {
            let token = tokens.fresh();
            tokens.inserted.pop();
            token
        });
        let token = token.expect("the world has tokens").to_string();
        lines.insert(at, &token);
        std::fs::write(clone.join("a"), lines.join("\n") + "\n").expect("write upstream file");
        // Only Git ever changes `b`: it must end the same everywhere.
        match self.world.rng.random_range(0..5) {
            0 => std::fs::write(clone.join("b"), format!("b{}\n", self.world.trace.len()))
                .expect("write upstream file"),
            1 => drop(std::fs::remove_file(clone.join("b"))),
            _ => {}
        }
        git_ok(&home, &clone, &["add", "-A"]);
        git_ok(&home, &clone, &["commit", "-q", "-m", "u"]);
        self.note(format!("upstream commit on {branch}: {token:?} at line {at}"));
    }

    fn random_commands(&mut self) -> VecDeque<Vec<String>> {
        let rng = &mut self.world.rng;
        let branch = GIT_BRANCHES[rng.random_range(0..GIT_BRANCHES.len())];
        let remote = format!("origin/{branch}");
        let read_only: [&[&str]; 3] = [&["status"], &["diff"], &["log", "--oneline"]];
        if rng.random_range(0..6) == 0 {
            let command = read_only[rng.random_range(0..read_only.len())];
            return VecDeque::from([command.iter().map(ToString::to_string).collect()]);
        }
        // (`rm` only with `deletions`: a file deleted for everyone loses what other peers typed
        // meanwhile, like any deletion.)
        let mut pool: Vec<Vec<&str>> = vec![
            vec!["fetch", "-q", "origin"],
            vec!["fetch", "-q", "origin"],
            vec!["fetch", "-q", "origin"],
            vec!["reset", "-q", "--hard", &remote],
            vec!["reset", "-q", "--hard", &remote],
            vec!["commit", "-q", "-a", "-m", "c"],
            vec!["commit", "-q", "-a", "-m", "c"],
            vec!["stash", "-q"],
            vec!["merge", "-q", "--no-edit", &remote],
            vec!["checkout", "-q", branch],
            vec!["checkout", "-q", "--", "a"],
            vec!["commit", "-q", "-a", "-m", "c"],
            vec!["commit", "-q", "-a", "-m", "c"],
            vec!["stash", "-q"],
            vec!["stash", "-q", "--include-untracked"],
            vec!["clean", "-fdq"],
            vec!["stash", "pop", "-q"],
            vec!["stash", "apply", "-q"],
            vec!["reset", "-q", "--hard"],
            vec!["reset", "-q", "--hard", "HEAD~1"],
            vec!["reset", "-q", "--hard", &remote],
            vec!["reset", "-q", "--soft", "HEAD~1"],
            vec!["merge", "-q", "--no-edit", &remote],
            vec!["merge", "-q", "--no-edit", branch],
            vec!["merge", "--abort"],
            vec!["rebase", "-q", &remote],
            vec!["rebase", "--abort"],
            vec!["pull", "-q", "--no-rebase", "--no-edit", "--autostash", "origin", branch],
            vec!["pull", "-q", "--rebase", "--autostash", "origin", branch],
            vec!["cherry-pick", &remote],
            vec!["cherry-pick", "--abort"],
            vec!["revert", "--no-edit", "HEAD"],
            vec!["restore", "a"],
        ];
        if self.deletions {
            pool.push(vec!["rm", "-q", "a"]);
        }
        // What people run after each other: bring upstream in, with local changes kept or not.
        let fetch = vec!["fetch", "-q", "origin"];
        let commit = vec!["commit", "-q", "-a", "-m", "c"];
        let stash = vec!["stash", "-q"];
        let pop = vec!["stash", "pop", "-q"];
        let behind = format!("{remote}~1");
        let sequences: [Vec<Vec<&str>>; 9] = [
            vec![fetch.clone(), vec!["merge", "-q", "--no-edit", &remote]],
            vec![fetch.clone(), vec!["reset", "-q", "--hard", &remote]],
            vec![stash.clone(), fetch.clone(), vec!["merge", "-q", "--no-edit", &remote], pop.clone()],
            vec![commit.clone(), fetch.clone(), vec!["rebase", "-q", &remote]],
            vec![commit.clone(), vec!["checkout", "-q", branch], vec!["merge", "-q", "--no-edit", "main"], pop.clone()],
            // One commit behind upstream, then that commit alone.
            vec![
                vec!["cherry-pick", "--abort"],
                stash.clone(),
                fetch,
                vec!["reset", "-q", "--hard", &behind],
                // (An upstream branch without a new commit ends in an empty one.)
                vec!["cherry-pick", "--allow-empty", "--keep-redundant-commits", &remote],
            ],
            vec![stash.clone(), pop],
            vec![stash, vec!["stash", "apply", "-q"]],
            vec![commit, vec!["revert", "--no-edit", "HEAD"]],
        ];
        if rng.random_range(0..3) == 0 {
            return sequences[rng.random_range(0..sequences.len())]
                .iter()
                .map(|command| command.iter().map(ToString::to_string).collect())
                .collect();
        }
        let n = rng.random_range(1..=3);
        repeat_with(|| {
            pool[rng.random_range(0..pool.len())]
                .iter()
                .map(ToString::to_string)
                .collect()
        })
        .take(n)
        .collect()
    }

    /// A peer asks the sharer to run Git.
    async fn request(&mut self) {
        if self.jobs.len() >= 3 {
            return;
        }
        let requester = self.world.rng.random_range(0..self.world.peers.len());
        let heads = self
            .ask(requester, |response_tx| DocMessage::GitHeads { response_tx })
            .await
            .unwrap_or_default();
        let commands = self.random_commands();
        let first: Vec<Vec<u8>> = commands[0].iter().map(|arg| arg.clone().into_bytes()).collect();
        let defer = !git_forward::only_reads(&first);
        let known = self.shared_tokens(requester);
        self.note(format!("request by {requester}: {commands:?} defer {defer}"));
        self.jobs.push_back(GitJob {
            requester,
            heads,
            known,
            commands,
            defer,
            waited: 0,
        });
    }

    /// The worker does the next thing for the job at the front of the queue.
    async fn advance(&mut self) {
        let Some(job) = self.jobs.front() else {
            return;
        };
        if self.window.is_none() {
            self.try_start().await;
            return;
        }
        match self.world.rng.random_range(0..8) {
            0 => self.end(false).await,
            _ if job.commands.is_empty() => self.end(true).await,
            _ => self.run_next_command(),
        }
    }

    async fn try_start(&mut self) {
        let Some(job) = self.jobs.front_mut() else {
            return;
        };
        let (heads, defer) = (job.heads.clone(), job.defer);
        let started = self
            .ask(0, |response_tx| DocMessage::GitStarted {
                heads,
                defer,
                response_tx,
            })
            .await;
        match started {
            Some(Ok(true)) => {
                self.window = Some(Window {
                    disk: self.host_disk(),
                });
                self.note("git starts".into());
                self.check_start();
            }
            Some(Ok(false)) => {
                let Some(job) = self.jobs.front_mut() else {
                    return;
                };
                job.waited += 1;
                let waited = job.waited;
                // The sharer is on the network all the time: the requester's changes keep coming.
                if waited > 2 {
                    self.world.sync_all_rounds(1).await;
                }
                // The worker gives up after ten seconds: "The joiner's edits did not reach the
                // sharer; Git was not run".
                if waited > 25 {
                    self.note("git did not start: the requester's edits did not arrive".into());
                    self.fail_before_start().await;
                }
            }
            _ => {
                self.note("git did not start: flushing failed".into());
                self.fail_before_start().await;
            }
        }
    }

    /// The worker's error path: reconcile, then report the error.
    async fn fail_before_start(&mut self) {
        let _ = self
            .ask(0, |response_tx| DocMessage::GitFinished { response_tx })
            .await;
        self.jobs.pop_front();
        self.check_not_deferring("after a job that did not start");
    }

    /// When Git starts, its file is the shared text, and that text holds what the requester had.
    fn check_start(&mut self) {
        let Some(job) = self.jobs.front() else {
            return;
        };
        let (known, requester) = (job.known.clone(), job.requester);
        // Outside writers whose watcher events are still on their way are not known to the actor.
        if !self.world.peers[0].watcher.is_empty() || self.io_faults {
            return;
        }
        let shared = match self.world.peers[0].actor.current_file_content(&self.world.path) {
            Some(Content::String(text)) => Some(text.clone().into_bytes()),
            _ => None,
        };
        let disk = self.host_disk();
        if shared != disk {
            self.world.violation.get_or_insert_with(|| format!(
                "Git started on {:?} but the shared text is {:?}",
                disk.map(|d| String::from_utf8_lossy(&d).into_owned()),
                shared.map(|d| String::from_utf8_lossy(&d).into_owned()),
            ));
            return;
        }
        let on_disk = tokens_of(disk.as_deref());
        for token in known {
            if !self.removed.contains(&token)
                && !self.exempt.contains(&token)
                && !on_disk.contains_key(&token)
                && !self.lost_with_editor(token)
            {
                self.world.violation.get_or_insert_with(|| format!(
                    "Git started without {token:?}, which peer {requester} had when it asked"
                ));
            }
        }
    }

    /// Whether the editor that typed `token` died before it reached its daemon.
    fn lost_with_editor(&self, token: char) -> bool {
        self.world
            .tokens
            .as_ref()
            .is_some_and(|tokens| tokens.lost_with_the_editor.contains(&token))
    }

    fn run_next_command(&mut self) {
        let Some(job) = self.jobs.front_mut() else {
            return;
        };
        let Some(args) = job.commands.pop_front() else {
            return;
        };
        let before = self.host_disk();
        let host = self.world.peers[0].dir.path().to_path_buf();
        let home = self.home();
        let b_before = std::fs::read(host.join("b")).ok();
        // Reverting the commit that added the file would delete it.
        if !self.deletions
            && args[0] == "revert" && run_git(&home, &host, &["rev-list", "--count", "HEAD"]).1.trim() == "1" {
            self.note("git revert skipped: it would delete the file".into());
            return;
        }
        let args_ref: Vec<&str> = args.iter().map(String::as_str).collect();
        let (ok, text) = run_git(&home, &host, &args_ref);
        let after = self.host_disk();
        self.note(format!(
            "git {args:?} -> {} ; file {:?} -> {:?}",
            if ok { "ok" } else { "failed" },
            before.as_deref().map(String::from_utf8_lossy),
            after.as_deref().map(String::from_utf8_lossy),
        ));
        let counts = self.stats.entry(command_kind(&args)).or_default();
        counts[0] += 1;
        counts[1] += u32::from(ok);
        counts[2] += u32::from(ok && before != after);
        if self.verbose && !ok {
            self.note(format!("  git said: {}", text.trim()));
        }
        self.git_changed(before.as_deref(), after.as_deref());
        if b_before != std::fs::read(host.join("b")).ok() {
            self.note("  git changed b".into());
        }
        if before != after || self.world.rng.random_bool(0.3) {
            let kind = match (&before, &after) {
                (None, _) => WatcherEventType::Created,
                (_, None) => WatcherEventType::Removed,
                _ => WatcherEventType::Changed,
            };
            self.world.peers[0].watcher.push_back(kind);
        }
        if let Some(window) = &mut self.window {
            window.disk = after;
        }
    }

    /// Tokens Git added to the disk are tokens of the world from now on; tokens it took away may
    /// be missing in the end.
    fn git_changed(&mut self, before: Option<&[u8]>, after: Option<&[u8]>) {
        // A file Git deletes is deleted: text typed meanwhile survives only while an editor
        // keeps the file open, which the world does not track.
        let deleted = before.is_some() && after.is_none();
        let (before, after) = (tokens_of(before), tokens_of(after));
        if deleted && let Some(tokens) = &self.world.tokens {
            self.removed.extend(tokens.inserted.iter().copied());
        }
        for token in before.keys().filter(|token| !after.contains_key(*token)) {
            self.removed.insert(*token);
        }
        for (token, count) in &after {
            if self.exempt.contains(token) {
                continue;
            }
            if *count > 1 {
                self.exempt.insert(*token);
                if let Some(tokens) = &mut self.world.tokens {
                    tokens.inserted.retain(|known| known != token);
                }
                continue;
            }
            self.removed.remove(token);
            if let Some(tokens) = &mut self.world.tokens
                && !tokens.inserted.contains(token)
            {
                tokens.inserted.push(*token);
            }
        }
    }

    /// The job ends: Git finished (`done`) or the requester disconnected, the worker failed or
    /// panicked. All end in `GitFinished`, which merges what Git changed and writes what was
    /// deferred.
    async fn end(&mut self, done: bool) {
        let Some(job) = self.jobs.pop_front() else {
            return;
        };
        self.window = None;
        let result = self
            .ask(0, |response_tx| DocMessage::GitFinished { response_tx })
            .await;
        self.note(format!("git ends (done {done}): {result:?}"));
        self.check_not_deferring("after a job ended");
        // Ending a deferring job rescans the directory; other writes wait for their watcher events.
        if matches!(result, Some(Ok(())))
            && (job.defer || self.world.peers[0].watcher.is_empty())
        {
            self.check_disk_is_shared("after a job ended");
        }
        if done && job.defer {
            let heads = self
                .ask(0, |response_tx| DocMessage::GitHeads { response_tx })
                .await
                .unwrap_or_default();
            self.barriers.push((job.requester, heads));
        }
    }

    /// The requester's daemon waits for the sharer's heads, then flushes its open files.
    async fn poll_barrier(&mut self) {
        if self.barriers.is_empty() {
            return;
        }
        let at = self.world.rng.random_range(0..self.barriers.len());
        let (requester, heads) = self.barriers[at].clone();
        let ready = self
            .ask(requester, |response_tx| DocMessage::GitReady { heads, response_tx })
            .await;
        if matches!(ready, Some(Ok(true))) {
            self.barriers.remove(at);
            self.note(format!("barrier of {requester} passes"));
            if requester != 0 && self.world.peers[requester].watcher.is_empty() {
                self.check_peer_disk_is_shared(requester, "when the exit barrier passed");
            }
        }
    }

    fn check_not_deferring(&mut self, when: &str) {
        let deferring = self.window.is_some() && self.jobs.front().is_some_and(|job| job.defer);
        let is_paused = self.world.peers[0].actor.files.is_paused();
        if is_paused != deferring {
            self.world
                .violation
                .get_or_insert_with(|| format!("{when}: actor defers writes: {is_paused}, should: {deferring}"));
        }
    }

    fn check_disk_is_shared(&mut self, when: &str) {
        self.check_peer_disk_is_shared(0, when);
    }

    fn check_peer_disk_is_shared(&mut self, p: usize, when: &str) {
        if self.io_faults {
            return;
        }
        let shared = match self.world.peers[p].actor.current_file_content(&self.world.path) {
            Some(Content::String(text)) => Some(text.clone().into_bytes()),
            _ => None,
        };
        let disk = std::fs::read(self.world.peers[p].dir.path().join("a")).ok();
        if shared != disk && !(shared.as_deref() == Some(b"") && disk.is_none()) {
            self.world.violation.get_or_insert_with(|| format!(
                "{when}: peer {p} file {:?} != shared text {:?}",
                disk.map(|d| String::from_utf8_lossy(&d).into_owned()),
                shared.map(|d| String::from_utf8_lossy(&d).into_owned()),
            ));
        }
    }

    /// A daemon died: its queue and Git die with it; a requester that died disconnects.
    async fn on_restart(&mut self, p: usize) {
        self.note(format!("git world: daemon {p} restarted"));
        self.barriers.retain(|(requester, _)| *requester != p);
        if p == 0 {
            // Changes the sharer made after its last save, which no peer has, are gone with its
            // process: the heads that requesters wait for may never arrive (a timeout warns).
            self.barriers.clear();
            self.jobs.clear();
            self.window = None;
        } else {
            if self.window.is_some() && self.jobs.front().is_some_and(|job| job.requester == p) {
                // The client disconnects: the worker cancels the job.
                self.end(false).await;
            }
            self.jobs.retain(|job| job.requester != p);
            self.barriers.retain(|(requester, _)| *requester != p);
        }
        self.check_not_deferring("after a daemon restarted");
    }

    async fn step(&mut self) {
        let trace_before = self.world.trace.len();
        match self.world.rng.random_range(0..13) {
            0 => self.request().await,
            1..=5 => self.advance().await,
            6 => self.poll_barrier().await,
            7 if self.world.rng.random_range(0..3) == 0 => self.upstream_commit(),
            _ => self.world.step().await,
        }
        for p in 0..self.world.peers.len() {
            if self.world.restarts[p] != self.seen_restarts[p] {
                self.seen_restarts[p] = self.world.restarts[p];
                self.on_restart(p).await;
            }
        }
        // The sharer's file changes in a window only by Git and the world's outside writes.
        let outside = self.world.trace[trace_before..]
            .iter()
            .any(|line| {
                line.starts_with("disk ")
                    || line.starts_with("replace ")
                    // The io-faults world's write that lands inside a disk access of the daemon.
                    || line.starts_with("outside write")
            });
        let deferring = self.jobs.front().is_some_and(|job| job.defer);
        let disk = self.host_disk();
        if let Some(window) = &mut self.window {
            if deferring && !outside && window.disk != disk {
                let expected = window.disk.as_deref().map(String::from_utf8_lossy).map(String::from);
                self.world.violation.get_or_insert_with(|| format!(
                    "the actor changed the file while Git ran: {expected:?} -> {:?}",
                    disk.as_deref().map(String::from_utf8_lossy)
                ));
            }
            window.disk = disk;
        }
        self.check_not_deferring("after a step");
        self.world.verify_cache("git world step");
        self.world.check_inside();
    }

    /// Ends what runs, lets everything settle and checks the end state.
    async fn finish(&mut self) -> Result<(), String> {
        while !self.jobs.is_empty() {
            if self.window.is_some() {
                self.end(false).await;
            } else {
                self.jobs.pop_front();
            }
        }
        self.world.end_faults().await;
        self.world.quiesce().await;
        // Waiting requesters see the sharer's heads once everything is delivered.
        for (requester, heads) in std::mem::take(&mut self.barriers) {
            let ready = self
                .ask(requester, |response_tx| DocMessage::GitReady { heads, response_tx })
                .await;
            if !matches!(ready, Some(Ok(true))) {
                self.world
                    .violation
                    .get_or_insert_with(|| format!("peer {requester} never got the sharer's heads"));
            }
        }
        self.check_not_deferring("at the end");
        if let Some(violation) = self.world.violation.clone() {
            return Err(violation);
        }
        if self.world.unsettled {
            return Err("sync did not settle".into());
        }
        self.world.check()?;
        self.check_other_file()?;
        self.check_tokens()
    }

    /// `b` is only ever changed by Git: every peer's file and shared text end as the sharer's.
    fn check_other_file(&mut self) -> Result<(), String> {
        let path = RelativePath::new("b");
        let host = std::fs::read(self.world.peers[0].dir.path().join("b")).ok();
        for (p, peer) in self.world.peers.iter_mut().enumerate() {
            let disk = std::fs::read(peer.dir.path().join("b")).ok();
            let shared = match peer.actor.current_file_content(&path) {
                Some(Content::String(text)) => Some(text.clone().into_bytes()),
                _ => None,
            };
            if disk != host || shared != host {
                let show = |bytes: &Option<Vec<u8>>| bytes.as_deref().map(String::from_utf8_lossy).map(String::from);
                return Err(format!(
                    "file b: sharer {:?}, peer {p} file {:?} shared {:?}",
                    show(&host),
                    show(&disk),
                    show(&shared)
                ));
            }
        }
        Ok(())
    }

    /// Every token is in every peer's text exactly once, unless Git took it off the disk or its
    /// editor died with it.
    fn check_tokens(&mut self) -> Result<(), String> {
        let tokens = self.world.tokens.as_ref().map(|t| (t.inserted.clone(), t.lost_with_the_editor.clone()));
        let Some((inserted, lost)) = tokens else {
            return Ok(());
        };
        for p in 0..self.world.peers.len() {
            let text = self.world.text_with_conflict_copies(p).unwrap_or_default();
            for token in &inserted {
                let n = text.chars().filter(|c| c == token).count();
                let gone_ok = lost.contains(token) || self.removed.contains(token);
                if n > 1 || (n == 0 && !gone_ok) {
                    return Err(format!(
                        "peer {p}: token {token:?} (U+{:04X}) appears {n} times in {text:?}",
                        *token as u32
                    ));
                }
            }
        }
        Ok(())
    }
}

/// One seed of the Git world: `steps` random steps, then everything ends and settles.
async fn run_git_world(
    seed: u64,
    peers: usize,
    steps: usize,
    persist: bool,
    io_faults: bool,
    deletions: bool,
) -> Result<GitStats, String> {
    let mut w = GitWorld::new(seed, peers, persist, io_faults).await;
    w.deletions = deletions;
    // Odd seeds with disk faults also fail, crash or write outside at any disk access.
    w.world.any_point_faults = io_faults && seed % 2 == 1;
    for _ in 0..steps {
        w.step().await;
        if let Some(duplicate) = w.world.duplicated_token() {
            w.world.violation.get_or_insert(duplicate);
        }
        if w.world.violation.is_some() {
            break;
        }
    }
    let result = w.finish().await;
    if std::env::var_os("GIT_WORLD_TRACE").is_some() {
        eprintln!("trace:\n{}", w.world.trace.join("\n"));
    }
    result.map(|()| w.stats.clone()).map_err(|error| {
        let peers: Vec<String> = (0..w.world.peers.len())
            .map(|p| {
                let actor = &mut w.world.peers[p].actor;
                format!("peer {p}: {:?}", actor.current_file_content(&w.world.path))
            })
            .collect();
        format!(
            "seed {seed}: {error}\n{}\ntrace:\n{}",
            peers.join("\n"),
            w.world.trace.join("\n")
        )
    })
}

#[tokio::test]
async fn git_commands_lose_and_repeat_no_edit_two_peers() {
    for seed in 0..seed_count(5) {
        if let Err(e) = run_git_world(60_000 + seed, 2, 150, false, false, false).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn git_commands_lose_and_repeat_no_edit_three_peers_with_restarts() {
    for seed in 0..seed_count(5) {
        if let Err(e) = run_git_world(61_000 + seed, 3, 200, true, false, false).await {
            panic!("{e}");
        }
    }
}

#[tokio::test]
async fn git_commands_lose_and_repeat_no_edit_when_disk_changes_fail_or_crash() {
    for seed in 0..seed_count(5) {
        if let Err(e) = run_git_world(62_000 + seed, 3, 200, true, true, false).await {
            panic!("{e}");
        }
    }
}

/// The worlds would pass vacuously if the commands failed or changed nothing. Over a fixed set of
/// seeds (the world is deterministic per seed), the common kinds of command must succeed at least
/// once, and those that rewrite the file must change it. Not asserted because they are rare in the
/// world: `cherry-pick`, `revert`, `stash apply` and the `--abort` commands (they need a
/// conflict or an interrupted command to be more than a no-op).
#[tokio::test]
async fn the_git_world_commands_succeed_and_change_the_file() {
    let mut total = GitStats::new();
    for seed in 0..20 {
        let stats = run_git_world(64_000 + seed, 1, 150, false, false, false)
            .await
            .unwrap_or_else(|e| panic!("{e}"));
        for (kind, counts) in stats {
            let sum = total.entry(kind).or_default();
            for (sum, count) in sum.iter_mut().zip(counts) {
                *sum += count;
            }
        }
    }
    eprintln!("git commands [ran, ok, changed the file]: {total:?}");
    let count = |kind: &str, what: usize| total.get(kind).map_or(0, |counts| counts[what]);
    for kind in [
        "checkout", "clean", "commit", "diff", "fetch", "log", "merge", "pull", "rebase", "reset",
        "restore", "stash", "stash pop", "status",
    ] {
        assert!(count(kind, 1) > 0, "no `git {kind}` succeeded: {total:?}");
    }
    for kind in ["checkout", "merge", "pull", "reset", "restore", "stash", "stash pop"] {
        assert!(count(kind, 2) > 0, "no `git {kind}` changed the file: {total:?}");
    }
}

/// Git deletes the file (`rm`, reverting its creation) and brings it back, with the sharer's editor
/// typing: what is typed once a deletion is over survives, and nothing is repeated. (Text typed
/// while the deleting command ran is dropped when no editor keeps the file open: explicit
/// restoration is an outside deletion that remains deleted.)
#[tokio::test]
async fn a_file_that_git_deletes_and_restores_loses_only_what_was_typed_meanwhile() {
    for seed in 0..seed_count(5) {
        if let Err(e) = run_git_world(63_000 + seed, 1, 150, false, false, true).await {
            panic!("{e}");
        }
    }
}

/// Seeds that once failed: (`seed`, `peers`, `steps`, `persist`, `io_faults`, `deletions`).
#[tokio::test]
async fn git_world_regression_seeds() {
    // The editor opened a file that was created while Git ran, whose text then changed outside:
    // the daemon had no record of the file on disk and merged the change as a second creation of
    // the same file, repeating the text.
    for (seed, peers, steps, persist, io_faults, deletions) in [(63_131, 1, 150, false, false, true)] {
        if let Err(e) = run_git_world(seed, peers, steps, persist, io_faults, deletions).await {
            panic!("{e}");
        }
    }
}

/// Reruns one seed of the Git world for debugging: `GIT_WORLD_SEED`, optionally
/// `GIT_WORLD_PEERS`, `GIT_WORLD_STEPS`, `GIT_WORLD_PERSIST`, `GIT_WORLD_IO_FAULTS` and `GIT_WORLD_DELETIONS`.
#[tokio::test]
async fn single_git_world_seed() {
    let var = |name: &str| std::env::var(name).ok().and_then(|s| s.parse::<u64>().ok());
    let Some(seed) = var("GIT_WORLD_SEED") else {
        return;
    };
    let peers = var("GIT_WORLD_PEERS").unwrap_or(2) as usize;
    let steps = var("GIT_WORLD_STEPS").unwrap_or(90) as usize;
    let persist = var("GIT_WORLD_PERSIST").unwrap_or(0) != 0;
    let io_faults = var("GIT_WORLD_IO_FAULTS").unwrap_or(0) != 0;
    let deletions = var("GIT_WORLD_DELETIONS").unwrap_or(0) != 0;
    if let Err(e) = run_git_world(seed, peers, steps, persist, io_faults, deletions).await {
        panic!("{e}");
    }
}
