// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::future::pending;
use std::{
    collections::HashMap,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, Weak},
    time::{Duration, Instant},
};

use futures::executor;
use notify::{
    Event, RecommendedWatcher, RecursiveMode, Result as NotifyResult, Watcher as NotifyWatcher,
    event::{CreateKind, EventKind, ModifyKind, RemoveKind, RenameMode},
};
use tokio::{
    sync::mpsc::{self, Receiver, Sender},
    task::JoinHandle,
    time::sleep,
};
use tracing::{debug, warn};

use crate::{config::AppConfig, sandbox};

#[derive(Debug, PartialEq, Eq)]
pub struct WatcherEvent {
    pub file_path: PathBuf,
    pub event_type: WatcherEventType,
}

#[derive(Debug, PartialEq, Eq, Clone)]
pub enum WatcherEventType {
    Created,
    Removed,
    Changed,
    /// The system lost events, the watcher failed, or a folder was made or moved here: any file may have
    /// changed. The path is that folder, or the shared directory.
    Lost,
}

struct PendingEvent {
    event_type: WatcherEventType,
    /// When to hand the event on. Not the time of day: when that is set back, an event would
    /// wait for as long as it was set back.
    due: Instant,
}

/// Returns events among the files in `base_dir` that are not ignored.
#[must_use]
pub struct Watcher {
    /// Before `_inner`, since Rust drops fields in this order. On macOS, dropping that waits for
    /// its thread, which may itself wait in `forward` for room in this channel. With the receiver
    /// still there, both waited forever and Ctrl+C did not stop the daemon.
    notify_receiver: Receiver<NotifyResult<Event>>,
    /// Kept, so that the watching goes on.
    _inner: Arc<Mutex<RecommendedWatcher>>,
    /// Asks the thread of `spawn_look_again` to work.
    look_again: std::sync::mpsc::Sender<()>,
    app_config: AppConfig,
    event_tx: Sender<WatcherEvent>,
    pending_events: HashMap<PathBuf, PendingEvent>,
}

/// Hands an event from the watcher's own thread to the task that sorts events.
fn forward(tx: &Sender<NotifyResult<Event>>, event: NotifyResult<Event>) {
    // A failure means the task is gone, as it is while the daemon stops: files may still change
    // then, and there is nobody left to tell.
    let _ = executor::block_on(tx.send(event));
}

/// A thread that, when asked, watches the folders made while the system dropped events, then tells
/// the daemon to look at every file. It ends with the `Watcher`.
///
/// Not in the `Watcher`'s task: `watch` waits for the thread that forwards events, which waits for
/// that task when many files change. Both waited forever, and the daemon did not stop.
fn spawn_look_again(
    inner: Weak<Mutex<RecommendedWatcher>>,
    base_dir: PathBuf,
    event_tx: Sender<WatcherEvent>,
) -> std::sync::mpsc::Sender<()> {
    let (look_again, requests) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        while requests.recv().is_ok() {
            while requests.try_recv().is_ok() {}
            // On Linux each folder is watched on its own; elsewhere new ones are included.
            if cfg!(target_os = "linux")
                && let Some(inner) = inner.upgrade()
                && let Ok(mut inner) = inner.lock()
                && let Err(error) = inner.watch(&base_dir, RecursiveMode::Recursive)
            {
                warn!("Cannot watch all folders anew: {error}");
            }
            let lost = WatcherEvent {
                file_path: base_dir.clone(),
                event_type: WatcherEventType::Lost,
            };
            if executor::block_on(event_tx.send(lost)).is_err() {
                return;
            }
        }
    });
    look_again
}

/// Why the shared directory cannot be watched, and what helps where that is known.
fn watch_failure(directory: &Path, error: &notify::Error) -> String {
    let advice = match &error.kind {
        notify::ErrorKind::MaxFilesWatch => {
            " The directory has more subdirectories than the system lets one user watch. On Linux, raise the limit with `sudo sysctl fs.inotify.max_user_watches=1048576` and start again."
        }
        notify::ErrorKind::Io(io) if io.raw_os_error() == Some(24) => {
            " Too many programs of this user watch files. On Linux, raise the limit with `sudo sysctl fs.inotify.max_user_instances=1024`, or stop some of them, and start again."
        }
        _ => "",
    };
    format!(
        "Cannot watch '{}' for changes: {error}.{advice}",
        directory.display()
    )
}

impl Watcher {
    /// # Errors
    ///
    /// When the system refuses to watch the directory.
    pub fn spawn(app_config: AppConfig) -> anyhow::Result<Receiver<WatcherEvent>> {
        Ok(Self::start(app_config)?.0)
    }

    /// Also returns the task that runs the watcher, which ends when nobody listens any more.
    fn start(app_config: AppConfig) -> anyhow::Result<(Receiver<WatcherEvent>, JoinHandle<()>)> {
        let (event_tx, event_rx) = mpsc::channel(1);

        let (tx, rx) = mpsc::channel(1);
        let failure = |error| anyhow::anyhow!(watch_failure(&app_config.base_dir, &error));
        let mut watcher =
            notify::recommended_watcher(move |res: NotifyResult<Event>| forward(&tx, res))
                .map_err(failure)?;

        watcher
            .watch(&app_config.base_dir, RecursiveMode::Recursive)
            .map_err(failure)?;

        let mut watcher = Self::new(watcher, rx, event_tx, app_config);

        let task = tokio::spawn(async move {
            watcher.run().await;
        });

        Ok((event_rx, task))
    }

    fn new(
        inner: RecommendedWatcher,
        notify_receiver: Receiver<NotifyResult<Event>>,
        event_tx: Sender<WatcherEvent>,
        app_config: AppConfig,
    ) -> Self {
        let inner = Arc::new(Mutex::new(inner));
        let look_again = spawn_look_again(
            Arc::downgrade(&inner),
            app_config.base_dir.clone(),
            event_tx.clone(),
        );
        Self {
            notify_receiver,
            _inner: inner,
            look_again,
            app_config,
            event_tx,
            pending_events: HashMap::default(),
        }
    }

    async fn run(&mut self) {
        loop {
            let timeout_maybe = self.upcoming_timeout();
            tokio::select! {
                WatcherEvent{ file_path, event_type } = Self::await_timeout(timeout_maybe) => {
                    // Remove triggered pending event.
                    self.pending_events.remove(&file_path);
                    if event_type == WatcherEventType::Lost && !self.has_shared_file(&file_path) {
                        continue;
                    }

                    let event = WatcherEvent { file_path, event_type };
                    if self.event_tx.send(event).await.is_err() {
                        // Nobody listens any more: the daemon is stopping.
                        return;
                    }
                }
                event = self.notify_receiver.recv() => {
                    let Some(event) = event else { return };
                    match event {
                        Ok(event) if !event.need_rescan() => self.handle(&event),
                        // The system dropped events (its queue was full) or the watcher reports
                        // an error. That must not end the daemon; but which files changed is
                        // unknown now, and no later event may come: the daemon looks at all.
                        _ => {
                            if self.look_again.send(()).is_err() {
                                return;
                            }
                        }
                    }
                }
            };
        }
    }

    /// Notes what an event of the operating system says about its files. An event with a number
    /// of paths other than the usual one is taken path by path: it must not stop the watching.
    fn handle(&mut self, event: &Event) {
        match event.kind {
            EventKind::Create(CreateKind::File) => {
                for path in &event.paths {
                    self.maybe_created(path);
                }
            }
            // Files made in it before the system watched it have no events.
            EventKind::Create(CreateKind::Folder) => {
                for path in &event.paths {
                    // macOS also tells that the shared directory was made, if that was just now.
                    if *path != self.app_config.base_dir {
                        self.add_pending(path, WatcherEventType::Lost);
                    }
                }
            }
            EventKind::Remove(RemoveKind::File) => {
                for path in &event.paths {
                    self.maybe_removed(path);
                }
            }
            EventKind::Modify(ModifyKind::Data(_)) => {
                for path in &event.paths {
                    self.maybe_modified(path);
                }
            }
            // Reading a file changes nothing; and Linux tells `Both` after `From` and `To` of the
            // same move.
            EventKind::Access(_) | EventKind::Modify(ModifyKind::Name(RenameMode::Both)) => {}
            // A move out of the shared directory, or into a folder made just now, tells only where
            // the file was; a move into the shared directory, only where it is. macOS does not
            // even tell which of the two.
            EventKind::Modify(ModifyKind::Name(_)) => {
                for path in &event.paths {
                    self.created_or_removed(path);
                }
            }
            e => {
                // Don't handle other events.
                // But log them! I'm curious what they are!
                debug!("Unhandled event in {:?}: {e:?}", event.paths);
            }
        }
    }

    /// Whether a look at all files can find one in this folder. A build makes many folders that
    /// Git ignores.
    fn has_shared_file(&self, folder: &Path) -> bool {
        sandbox::enumerate_non_ignored_files(&self.app_config)
            .iter()
            .any(|file| file.starts_with(folder))
    }

    /// A file was moved to this path or away from it: which of the two, the disk tells.
    fn created_or_removed(&mut self, file_path: &Path) {
        match sandbox::exists(&self.app_config.base_dir, file_path) {
            // No event tells of the files in a folder that was moved here.
            Ok(true) if sandbox::is_dir(&self.app_config.base_dir, file_path) => {
                self.add_pending(file_path, WatcherEventType::Lost);
            }
            Ok(true) => self.maybe_created(file_path),
            Ok(false) => self.maybe_removed(file_path),
            Err(error) => {
                debug!(
                    "Ignoring creation/removal of '{}' because of an error: {}",
                    file_path.display(),
                    error
                );
            }
        }
    }

    fn upcoming_timeout(&self) -> Option<(Duration, WatcherEvent)> {
        let next_pending_maybe = self
            .pending_events
            .iter()
            .min_by_key(|(_, pending_event)| pending_event.due);
        if let Some((next_file_path, next_pending_event)) = next_pending_maybe {
            let pending_event = WatcherEvent {
                file_path: next_file_path.clone(),
                event_type: next_pending_event.event_type.clone(),
            };

            // Zero when it is already due.
            let wait = next_pending_event
                .due
                .saturating_duration_since(Instant::now());
            Some((wait, pending_event))
        } else {
            None
        }
    }

    async fn await_timeout(timeout: Option<(Duration, WatcherEvent)>) -> WatcherEvent {
        if let Some((duration, event)) = timeout {
            sleep(duration).await;
            event
        } else {
            // Await forever.
            pending::<WatcherEvent>().await
        }
    }

    fn maybe_created(&mut self, file_path: &Path) {
        match sandbox::ignored(&self.app_config, file_path) {
            Ok(is_ignored) => {
                if is_ignored {
                    debug!("Ignoring creation of '{}'", file_path.display());
                    return;
                }
                // We only dispatch the event, if ignore check worked and it's not ignored.
            }
            Err(error) => {
                debug!(
                    "Ignoring creation of '{}' because of an error: {}",
                    file_path.display(),
                    error
                );
                return;
            }
        }

        self.add_pending(file_path, WatcherEventType::Created);
    }

    fn maybe_removed(&mut self, file_path: &Path) {
        // TODO: We should check whether the file was ignored here. But how?
        self.add_pending(file_path, WatcherEventType::Removed);
    }

    fn maybe_modified(&mut self, file_path: &Path) {
        match sandbox::ignored(&self.app_config, file_path) {
            Ok(is_ignored) => {
                if is_ignored {
                    debug!("Ignoring modification of '{}'", file_path.display());
                    return;
                }
                // We only dispatch the event, if ignore check worked and it's not ignored.
            }
            Err(error) => {
                debug!(
                    "Ignoring modification of '{}' because of an error: {}",
                    file_path.display(),
                    error
                );
                return;
            }
        }

        self.add_pending(file_path, WatcherEventType::Changed);
    }

    fn add_pending(&mut self, file_path: &Path, mut event_type: WatcherEventType) {
        if let Some(pending_event) = self.pending_events.get(file_path) {
            event_type = match (pending_event.event_type.clone(), event_type.clone()) {
                (WatcherEventType::Created, WatcherEventType::Changed) => {
                    // Keep the type at "Created", even if it is modified afterwards.
                    WatcherEventType::Created
                }
                (
                    WatcherEventType::Removed | WatcherEventType::Changed,
                    WatcherEventType::Created,
                ) => {
                    // Because the file seems to have existed before, change the type to "Changed".
                    WatcherEventType::Changed
                }
                _ => {
                    // Set the desired `event_type`.
                    event_type
                }
            }
        }

        let due = Instant::now() + Duration::from_millis(100);
        self.pending_events
            .insert(file_path.into(), PendingEvent { event_type, due });
    }
}

#[cfg(test)]
mod tests {
    use tempfile::{TempDir, tempdir};

    use super::*;

    fn create_temp_dir_and_app_config() -> (TempDir, PathBuf, AppConfig) {
        let dir = tempdir().expect("Failed to create temp directory");

        // We canonicalize the path here, because on macOS, TempDir gives us paths in /var/, which
        // symlinks to /private/var/. But the paths in the file events are always in /private/var/.
        // If we wouldn't canonicalize, the watcher would ignore basically all events.
        let dir_path = dir.path().canonicalize().unwrap();

        let app_config = AppConfig {
            base_dir: dir_path.clone(),
            ..Default::default()
        };

        (dir, dir_path, app_config)
    }

    /// A file changes while the daemon stops: the task that sorts events is gone. The watcher's
    /// thread drops the event; it used to panic with "Unable to send over mpsc channel".
    #[test]
    fn an_event_after_the_daemon_stopped_listening_is_dropped() {
        let (tx, rx) = mpsc::channel(1);
        drop(rx);
        forward(&tx, Ok(Event::new(EventKind::Any)));
    }

    /// The watcher's task ends, and not by a panic, once nobody takes its events.
    #[tokio::test]
    async fn the_watcher_ends_when_nobody_listens() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();
        let (events, task) = Watcher::start(app_config).expect("watching");
        drop(events);
        sandbox::write_file(&dir_path, &dir_path.join("file"), b"hi").expect("written");
        tokio::time::timeout(Duration::from_secs(10), task)
            .await
            .expect("the watcher ends")
            .expect("without a panic");
    }

    /// Files change faster than the daemon handles them while it stops. On macOS the drop of the
    /// watcher waited forever for its thread.
    #[test]
    fn stopping_during_many_file_changes_ends() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();
        // One thread, which never gets to run the watcher's task: no event is taken.
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .build()
            .expect("a runtime");
        let events = runtime.block_on(async { Watcher::spawn(app_config) });
        for number in 0..20 {
            let path = dir_path.join(format!("file{number}"));
            sandbox::write_file(&dir_path, &path, b"hi").expect("written");
            std::thread::sleep(Duration::from_millis(50));
        }
        let (done_tx, done_rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            drop(runtime);
            done_tx.send(())
        });
        done_rx
            .recv_timeout(Duration::from_secs(20))
            .expect("the watcher stops");
        drop(events);
    }

    /// A directory that cannot be watched was a panic with the bare error. It is an error that
    /// says what to do, where that is known (Linux counts watched directories per user).
    #[tokio::test]
    async fn a_directory_that_cannot_be_watched_is_an_error_with_advice() {
        let (dir, dir_path, mut app_config) = create_temp_dir_and_app_config();
        app_config.base_dir = dir_path.join("missing");
        let error = Watcher::spawn(app_config).expect_err("refused");
        assert!(error.to_string().contains("Cannot watch"), "{error}");
        drop(dir);

        let full = notify::Error::new(notify::ErrorKind::MaxFilesWatch);
        let text = watch_failure(Path::new("/shared"), &full);
        assert!(text.contains("fs.inotify.max_user_watches"), "{text}");
        let many = notify::Error::io(std::io::Error::from_raw_os_error(24));
        let text = watch_failure(Path::new("/shared"), &many);
        assert!(text.contains("fs.inotify.max_user_instances"), "{text}");
    }

    /// When more files change at once than the system queues events for, it drops events and
    /// says so. Nothing was done about that: changes whose events were dropped stayed unseen
    /// until some later event. The same for an error of the watcher.
    #[tokio::test]
    async fn lost_events_are_reported_so_that_every_file_is_looked_at() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();
        let (event_tx, mut event_rx) = mpsc::channel(1);
        let (tx, rx) = mpsc::channel(1);
        let mut watcher = Watcher::new(
            notify::recommended_watcher(|_: NotifyResult<Event>| {}).expect("a watcher"),
            rx,
            event_tx,
            app_config,
        );
        let task = tokio::spawn(async move { watcher.run().await });
        let lost = || {
            Some(WatcherEvent {
                file_path: dir_path.clone(),
                event_type: WatcherEventType::Lost,
            })
        };

        let dropped = Event::new(EventKind::Other).set_flag(notify::event::Flag::Rescan);
        for report in [Ok(dropped), Err(notify::Error::generic("failed"))] {
            tx.send(report).await.expect("sent");
            let told = tokio::time::timeout(Duration::from_secs(10), event_rx.recv()).await;
            assert_eq!(told.expect("the daemon is told"), lost());
        }
        task.abort();
    }

    /// The same with a real watcher while many files change, and a folder made while events were
    /// lost is watched afterwards.
    #[tokio::test]
    async fn lost_events_while_files_change_do_not_stop_the_watching() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();
        let (event_tx, mut event_rx) = mpsc::channel(1);
        let (tx, rx) = mpsc::channel(1);
        let errors = tx.clone();
        let mut inner =
            notify::recommended_watcher(move |event| forward(&tx, event)).expect("a watcher");
        // On Linux not watching yet, as if the event of the new folder was lost. Elsewhere, one
        // watch includes new folders, and `spawn_look_again` does not repeat it.
        if !cfg!(target_os = "linux") {
            inner
                .watch(&dir_path, RecursiveMode::Recursive)
                .expect("watched");
        }
        sandbox::create_dir_all(&dir_path, &dir_path.join("new")).expect("made");
        let mut watcher = Watcher::new(inner, rx, event_tx, app_config);
        let task = tokio::spawn(async move { watcher.run().await });

        let (stop_tx, stop_rx) = std::sync::mpsc::channel::<()>();
        let file = dir_path.join("new/file");
        let writer = std::thread::spawn(move || {
            while stop_rx.try_recv().is_err() {
                std::fs::write(&file, "hi").expect("written");
                std::thread::sleep(Duration::from_millis(1));
            }
        });
        let next = Duration::from_secs(20);
        for _ in 0..30 {
            errors
                .send(Err(notify::Error::generic("failed")))
                .await
                .expect("sent");
            loop {
                let event = tokio::time::timeout(next, event_rx.recv()).await;
                let event = event.expect("still watching").expect("still running");
                if event.event_type == WatcherEventType::Lost {
                    break;
                }
            }
        }
        stop_tx.send(()).expect("stops");
        writer.join().expect("no panic");
        std::fs::write(dir_path.join("new/last"), "hi").expect("written");
        loop {
            let event = tokio::time::timeout(next, event_rx.recv()).await;
            let event = event.expect("still watching").expect("still running");
            if event.file_path.ends_with("new/last") {
                break;
            }
        }
        task.abort();
    }

    /// An event without a path, or with more paths than usual, does not stop the watching.
    #[test]
    fn an_event_with_an_unusual_number_of_paths_is_taken_path_by_path() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();
        let (event_tx, _event_rx) = mpsc::channel(1);
        let (_tx, rx) = mpsc::channel(1);
        let mut watcher = Watcher::new(
            notify::recommended_watcher(|_: NotifyResult<Event>| {}).expect("a watcher"),
            rx,
            event_tx,
            app_config,
        );
        let kinds = [
            EventKind::Create(CreateKind::File),
            EventKind::Remove(RemoveKind::File),
            EventKind::Modify(ModifyKind::Data(notify::event::DataChange::Any)),
            EventKind::Modify(ModifyKind::Name(RenameMode::To)),
            EventKind::Modify(ModifyKind::Name(RenameMode::Any)),
        ];
        for (number, kind) in kinds.into_iter().enumerate() {
            watcher.handle(&Event::new(kind));
            let mut event = Event::new(kind);
            for name in ["a", "b", "c"] {
                let path = dir_path.join(format!("{name}{number}"));
                sandbox::write_file(&dir_path, &path, b"hi").expect("written");
                event = event.add_path(path);
            }
            watcher.handle(&event);
        }
        assert_eq!(watcher.pending_events.len(), 15);
    }

    #[tokio::test]
    async fn create() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();

        let mut file = dir_path.clone();
        file.push("file");

        let mut watcher = Watcher::spawn(app_config).expect("watching");
        sandbox::write_file(&dir_path, &file, b"hi").unwrap();

        assert_eq!(
            watcher.recv().await,
            Some(WatcherEvent {
                file_path: file,
                event_type: WatcherEventType::Created,
            })
        );
    }

    #[tokio::test]
    #[cfg(target_os = "linux")]
    async fn change() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();

        let mut file = dir_path.clone();
        file.push("file");
        sandbox::write_file(&dir_path, &file, b"hi").unwrap();

        let mut watcher = Watcher::spawn(app_config).expect("watching");

        sandbox::write_file(&dir_path, &file, b"yo").unwrap();

        assert_eq!(
            watcher.recv().await,
            Some(WatcherEvent {
                file_path: file,
                event_type: WatcherEventType::Changed,
            })
        );
    }

    #[tokio::test]
    async fn remove() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();

        let mut file = dir_path.clone();
        file.push("file");
        sandbox::write_file(&dir_path, &file, b"hi").unwrap();

        let mut watcher = Watcher::spawn(app_config).expect("watching");

        sandbox::remove_file(&dir_path, &file).unwrap();

        assert_eq!(
            watcher.recv().await,
            Some(WatcherEvent {
                file_path: file,
                event_type: WatcherEventType::Removed,
            })
        );
    }

    #[tokio::test]
    async fn rename() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();

        let mut file = dir_path.clone();
        file.push("file");
        let mut file_new = dir_path.clone();
        file_new.push("file2");
        sandbox::write_file(&dir_path, &file, b"hi").unwrap();

        let mut watcher = Watcher::spawn(app_config).expect("watching");

        sandbox::rename_file(&dir_path, &file, &file_new).unwrap();

        assert_eq!(
            watcher.recv().await,
            Some(WatcherEvent {
                file_path: file,
                event_type: WatcherEventType::Removed,
            })
        );

        assert_eq!(
            watcher.recv().await,
            Some(WatcherEvent {
                file_path: file_new,
                event_type: WatcherEventType::Created,
            })
        );
    }

    /// A move of which only one end is in the shared directory was not noticed until some other
    /// file changed.
    #[tokio::test]
    async fn moves_out_of_and_into_the_shared_directory() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();
        let outside = tempdir().expect("a directory");
        std::fs::write(dir_path.join("out"), "hi").expect("written");
        std::fs::write(outside.path().join("in"), "hi").expect("written");
        std::fs::create_dir(outside.path().join("folder")).expect("made");
        std::fs::write(outside.path().join("folder/file"), "hi").expect("written");
        let mut watcher = Watcher::spawn(app_config).expect("watching");

        for (from, to, event_type) in [
            (
                dir_path.join("out"),
                outside.path().join("out"),
                WatcherEventType::Removed,
            ),
            (
                outside.path().join("in"),
                dir_path.join("in"),
                WatcherEventType::Created,
            ),
            (
                outside.path().join("folder"),
                dir_path.join("folder"),
                WatcherEventType::Lost,
            ),
            (
                dir_path.join("folder"),
                outside.path().join("folder"),
                WatcherEventType::Removed,
            ),
        ] {
            let file_path = if from.starts_with(&dir_path) {
                from.clone()
            } else {
                to.clone()
            };
            std::fs::rename(&from, &to).expect("moved");
            let event = tokio::time::timeout(Duration::from_secs(10), watcher.recv()).await;
            assert_eq!(
                event.expect("noticed"),
                Some(WatcherEvent {
                    file_path,
                    event_type
                })
            );
        }
    }

    /// Files made in a new folder before the system watched it were not noticed. Here the system
    /// watches nothing, and tells only of the folders.
    #[tokio::test]
    async fn files_made_together_with_their_folder() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();
        let (event_tx, mut event_rx) = mpsc::channel(1);
        let (tx, rx) = mpsc::channel(1);
        let mut watcher = Watcher::new(
            notify::recommended_watcher(|_: NotifyResult<Event>| {}).expect("a watcher"),
            rx,
            event_tx,
            app_config,
        );
        let task = tokio::spawn(async move { watcher.run().await });
        std::fs::write(dir_path.join(".ignore"), "build").expect("written");
        let itself = Event::new(EventKind::Create(CreateKind::Folder)).add_path(dir_path.clone());
        tx.send(Ok(itself)).await.expect("sent");
        for name in ["build", "empty", "new"] {
            let folder = dir_path.join(name);
            std::fs::create_dir(&folder).expect("made");
            if name != "empty" {
                std::fs::write(folder.join("file"), "hi").expect("written");
            }
            let event = Event::new(EventKind::Create(CreateKind::Folder)).add_path(folder);
            tx.send(Ok(event)).await.expect("sent");
        }
        let event = tokio::time::timeout(Duration::from_secs(10), event_rx.recv()).await;
        assert_eq!(
            event.expect("noticed"),
            Some(WatcherEvent {
                file_path: dir_path.join("new"),
                event_type: WatcherEventType::Lost,
            })
        );
        task.abort();
    }

    #[tokio::test]
    async fn ignore() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();

        let mut gitignore = dir_path.clone();
        gitignore.push(".ignore");
        sandbox::write_file(&dir_path, &gitignore, b"file").unwrap();

        sleep(Duration::from_millis(100)).await;
        let mut watcher = Watcher::spawn(app_config).expect("watching");

        let mut file = dir_path.clone();
        file.push("file");
        let mut file2 = dir_path.clone();
        file2.push("file2");

        sandbox::write_file(&dir_path, &file, b"hi").unwrap();
        sandbox::write_file(&dir_path, &file2, b"ho").unwrap();

        assert_eq!(
            watcher.recv().await,
            Some(WatcherEvent {
                file_path: file2,
                event_type: WatcherEventType::Created,
            })
        );
    }

    #[tokio::test]
    async fn remove_then_create() {
        let (_dir, dir_path, app_config) = create_temp_dir_and_app_config();

        let mut file = dir_path.clone();
        file.push("file");
        sandbox::write_file(&dir_path, &file, b"hi").unwrap();

        let mut watcher = Watcher::spawn(app_config).expect("watching");

        sandbox::remove_file(&dir_path, &file).unwrap();
        sandbox::write_file(&dir_path, &file, b"i'm back").unwrap();

        assert_eq!(
            watcher.recv().await,
            Some(WatcherEvent {
                file_path: file,
                event_type: WatcherEventType::Changed,
            })
        );
    }
}
