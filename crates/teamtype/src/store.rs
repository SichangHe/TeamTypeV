// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! What the daemon knows, saved in one SQLite file: the document's changes, the state of each
//! file (`file_core::State`), and how far each editor's edits are applied. One save is one
//! transaction, so all of it is from the same moment. Design: `docs/file-store.md`.
//!
//! A finished save survives a killed process and a power cut: one `fsync` per save.

use std::collections::HashMap;
use std::fmt;
use std::fs::{File, TryLockError};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail, ensure};
use automerge::ChangeHash;
use rusqlite::{Connection, ErrorCode, OpenFlags, OptionalExtension, Transaction, params};

use crate::document::{self, Document};
use crate::editor_protocol::Version;
use crate::file_core::{Content, Staged, State};
use crate::path::RelativePath;
use crate::sandbox;
use crate::types::EditorTextDelta;
use crate::types::{TextDelta, TextOp};

pub const STORE_FILE: &str = "store";
const WAL_FILE: &str = "store-wal";
pub const LOCK_FILE: &str = "lock";
/// Is there while `teamtypev client` holds the lock to save: whoever wants the lock then waits.
pub const SAVING_FILE: &str = "saving";
const MAX_OFFLINE_SAVE: Duration = Duration::from_secs(30);
const README: &str = "The shared history of TeamTypeV. A TeamTypeV that cannot read it is older than \
the one that made it: update it.\n";
/// `TTyV`, in the file's header: another program's SQLite file is not taken for a store.
const APPLICATION_ID: i32 = 0x5454_7956;
/// Counts up when an older program could no longer read the store correctly.
const VERSION: i32 = 4;
/// Less than this is not worth to be written again, or removed.
const MIN_ADDED_BYTES: usize = 256 * 1024;
// The bytes of a content are there only if the saved document cannot give them (`Origin::is_text`).
const SCHEMA: &str = "
    CREATE TABLE change (id INTEGER PRIMARY KEY, bytes BLOB NOT NULL) STRICT;
    CREATE TABLE content (hash BLOB PRIMARY KEY, bytes BLOB NOT NULL) STRICT;
    CREATE TABLE file (
        path TEXT PRIMARY KEY,
        base BLOB,               -- hash of the content; NULL: no file
        elsewhere INTEGER NOT NULL,
        base_from TEXT,          -- see `Origin`
        new BLOB,                -- hash; NULL: the file is to go; meaningless without staged
        new_from TEXT,
        staged INTEGER,          -- name of the staged file; NULL: the state is Clean
        id INTEGER,              -- identity of the file that moves
        synced INTEGER NOT NULL  -- see `Entry::synced_ns`
    ) STRICT;
    CREATE TABLE boot (id TEXT NOT NULL) STRICT; -- since when what is not synced may be relied on
    CREATE TABLE displaced (name INTEGER PRIMARY KEY, path TEXT NOT NULL, base BLOB, base_from TEXT) STRICT;
    CREATE TABLE applied (
        session TEXT PRIMARY KEY,
        n INTEGER NOT NULL,      -- last applied edit; 0: opened
        at INTEGER NOT NULL,     -- when, in seconds since 1970
        version TEXT             -- see `Applied::version`; NULL: not known
    ) STRICT, WITHOUT ROWID;
";

/// How the document came from a content of a file: it had `changes` more when these were its heads. The
/// changes since then it knows by itself. Two texts alone do not tell what was typed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Origin {
    pub heads: Vec<ChangeHash>,
    pub changes: TextDelta,
}

impl Origin {
    /// Whether the content is the very text that the document had at `heads`.
    fn is_text(&self) -> bool {
        let stays = |op: &TextOp| matches!(op, TextOp::Retain(_));
        self.changes.0.iter().all(stays)
    }

    /// Of the document's own text.
    pub fn text_at(heads: Vec<ChangeHash>) -> Self {
        let changes = TextDelta::default();
        Self { heads, changes }
    }

    /// The heads, then each change: characters that stay, or negative, that go, or text that comes.
    fn to_json(&self) -> String {
        let heads: Vec<_> = self.heads.iter().map(ToString::to_string).collect();
        let changes = self.changes.0.iter().map(|op| match op {
            TextOp::Retain(n) => n.cast_signed().into(),
            TextOp::Delete(n) => (-n.cast_signed()).into(),
            TextOp::Insert(text) => text.as_str().into(),
        });
        let changes: Vec<serde_json::Value> = changes.collect();
        serde_json::json!([heads, changes]).to_string()
    }

    /// `None`: a comparison of the texts has to do.
    fn from_json(json: &str) -> Option<Self> {
        let (heads, ops) =
            serde_json::from_str::<(Vec<String>, Vec<serde_json::Value>)>(json).ok()?;
        let heads = heads.iter().map(|it| it.parse().ok());
        let heads = heads.collect::<Option<Vec<ChangeHash>>>()?;
        let mut changes = TextDelta::default();
        for op in ops {
            match (op.as_str(), op.as_i64()) {
                (Some(text), _) => changes.insert(text),
                (_, Some(n)) if n > 0 => changes.retain(usize::try_from(n).ok()?),
                (_, Some(n)) => changes.delete(usize::try_from(n.unsigned_abs()).ok()?),
                _ => return None,
            }
        }
        Some(Self { heads, changes })
    }
}

/// What is saved about a shared file.
#[derive(Debug, PartialEq, Eq)]
pub struct Entry {
    pub state: State,
    /// Of the base, and of what is to be written; `None`: not known.
    pub base_from: Option<Origin>,
    pub new_from: Option<Origin>,
    /// The file was on another disk than the shared directory. If that is not so for a missing
    /// file, its disk came or went, and the file is not deleted.
    pub elsewhere: bool,
    /// When (ns) the file last changed before it went to the disk itself, as the base says. If it
    /// changed later, or without a time (`UNSYNCED` and the other ones up to 0): a power cut may bring
    /// back an older one, or a part of it, or none.
    pub synced_ns: i64,
}

/// `Entry::synced_ns`: nothing of the file is surely on the disk itself.
pub const UNSYNCED: i64 = 0;
/// But a file with this name is: since then only exchanges changed it, which leave it no moment without
/// one. When it is missing, somebody deleted it.
pub const NAME_SYNCED: i64 = -1;
/// A file with this name is, if all are there that were taken out of its place: an exchange came after
/// it was there, and file systems keep that order.
pub const NAME_IF_DISPLACED: i64 = -2;

impl Entry {
    /// A file never seen.
    pub const NEW: Self = Self {
        state: State::Clean { base: None },
        base_from: None,
        new_from: None,
        elsewhere: false,
        synced_ns: UNSYNCED,
    };
}

/// A file that the daemon took out of the place of a shared one; the document has all text up to
/// `base`.
#[derive(Debug, PartialEq, Eq)]
pub struct Displaced {
    pub path: RelativePath,
    pub base: Content,
    pub from: Option<Origin>,
}

/// How far the edits of one editor session are in the document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Applied {
    /// The number of the last edit; 0: the session was opened.
    pub n: u64,
    /// When that was, in seconds since 1970.
    pub at: i64,
    /// Which version of the document the editor's text is after edit `n` and the edits of
    /// `ahead`, which the daemon sent it since then.
    pub version: Option<Version>,
}

/// More is not saved: the texts are then compared.
pub const MAX_AHEAD_BYTES: usize = 64 * 1024;

impl Applied {
    /// `n` of a session that was asked about before anything of it came. It is known, so that no
    /// `open` of it is taken later, also by the next daemon; `applied` goes on telling nothing.
    pub const BARRED: u64 = u64::MAX;

    /// The number of the last edit, if anything of the session came.
    #[must_use]
    pub fn last(&self) -> Option<u64> {
        (self.n != Self::BARRED).then_some(self.n)
    }

    /// The editor got `deltas`, and then its text, once it applied them all, is at `heads`; `None`:
    /// more of the same change is to come.
    pub fn sent(
        &mut self,
        heads: Option<Vec<String>>,
        deltas: impl Iterator<Item = EditorTextDelta>,
    ) {
        let Some(version) = &mut self.version else {
            return;
        };
        if let Some(heads) = heads {
            version.heads = heads;
        }
        version.ahead.extend(deltas);
        let ops = version.ahead.iter().flat_map(|delta| &delta.0);
        if ops.map(|op| op.replacement.len() + 64).sum::<usize>() > MAX_AHEAD_BYTES {
            self.version = None;
        }
    }

    /// The answer to `applied` about a session.
    pub fn answer(applied: Option<&Self>) -> serde_json::Value {
        let applied = applied.filter(|applied| applied.last().is_some());
        match applied {
            Some(Self {
                n,
                version: Some(version),
                ..
            }) if !version.heads.is_empty() => {
                serde_json::json!({"n": n, "version": version})
            }
            _ => serde_json::json!({"n": applied.map(|applied| applied.n)}),
        }
    }
}

/// Everything a store has.
#[derive(Debug, Default)]
pub struct Saved {
    /// The store was made just now.
    pub is_new: bool,
    /// The computer was started again since the last save, or nobody can tell: what was not synced may
    /// be lost.
    pub is_other_boot: bool,
    /// For `Document::try_load`; empty in a new store.
    pub changes: Vec<u8>,
    pub files: HashMap<RelativePath, Entry>,
    /// By the name of the staged file.
    pub displaced: HashMap<u64, Displaced>,
    pub applied: HashMap<String, Applied>,
    /// Contents that only the document has: empty until `find_contents`.
    unread: Vec<Unread>,
}

/// A content of which only the hash is saved, and who has it.
#[derive(Debug)]
struct Unread {
    owner: Owner,
    hash: [u8; 32],
    heads: Vec<ChangeHash>,
}

#[derive(Debug)]
enum Owner {
    Base(RelativePath),
    New(RelativePath),
    Displaced(u64),
}

impl Saved {
    /// Takes the contents that the store does not have from its document, which `changes` gave.
    ///
    /// # Errors
    ///
    /// When the document has another content than was saved: without its base a file cannot be merged.
    pub fn find_contents(&mut self, doc: &Document) -> Result<()> {
        for Unread { owner, hash, heads } in std::mem::take(&mut self.unread) {
            let path = match &owner {
                Owner::Base(path) | Owner::New(path) => path,
                Owner::Displaced(name) => &self.displaced[name].path,
            };
            let is_it = |content: &Content| {
                let hash_of = |bytes: &Vec<u8>| *blake3::hash(bytes).as_bytes();
                content.as_ref().map(hash_of) == Some(hash)
            };
            // Most files are as they were written last.
            let now = doc.current_file_content(path).map(bytes_of);
            let content = if is_it(&now) {
                now
            } else if doc.has_changes(&heads) {
                let text = doc.file_content_at(path, &heads).map(String::into_bytes);
                text.or_else(|_| doc.get_bytes_at(path, &heads)).ok()
            } else {
                None
            };
            ensure!(is_it(&content), "The document lacks a text of {path}");
            let state = |files: &mut HashMap<_, _>, path, set: fn(&mut State, Content)| {
                let entry: &mut Entry = files.get_mut(path).expect("was read");
                set(&mut entry.state, content.clone());
            };
            match &owner {
                Owner::Base(path) => state(&mut self.files, path, |state, content| {
                    let (State::Clean { base } | State::Intent { base, .. }) = state;
                    *base = content;
                }),
                Owner::New(path) => state(&mut self.files, path, |state, content| {
                    if let State::Intent { new, .. } = state {
                        *new = content;
                    }
                }),
                Owner::Displaced(name) => {
                    let displaced = self.displaced.get_mut(name).expect("was read");
                    displaced.base = content;
                }
            }
        }
        Ok(())
    }
}

fn bytes_of(content: &document::Content) -> Vec<u8> {
    match content {
        document::Content::String(text) => text.as_bytes().to_vec(),
        document::Content::Bytes(bytes) => bytes.clone(),
    }
}

/// One save: what changed since the last one.
#[derive(Debug)]
pub struct Changed<'a> {
    pub changes: Changes<'a>,
    pub files: Vec<(&'a RelativePath, &'a Entry)>,
    /// `None`: it is not watched any more.
    pub displaced: Vec<(u64, Option<&'a Displaced>)>,
    /// `None`: the session is forgotten.
    pub applied: Vec<(&'a str, Option<Applied>)>,
    /// All files were looked at since the computer was started: [`Saved::is_other_boot`] is over.
    pub ends_other_boot: bool,
}

/// The document's part of a save.
#[derive(Debug, Clone, Copy)]
pub enum Changes<'a> {
    /// `Document::save_incremental` since the last save.
    Added(&'a [u8]),
    /// `Document::save`, in place of everything saved before.
    All(&'a [u8]),
}

/// The files that SQLite has open, and the lock, by device and inode number.
type OpenFiles = [Option<(u64, u64)>; 3];

#[derive(Debug)]
pub struct Store {
    connection: Connection,
    base_dir: PathBuf,
    dir: PathBuf,
    open: OpenFiles,
    n_full_bytes: usize,
    n_added_bytes: usize,
    /// How many bytes of contents were saved since those that nobody needs were removed.
    n_unclean_bytes: usize,
    /// The store names an older start of the computer.
    is_other_boot: bool,
    /// Held while the store is open: one daemon at a time.
    _lock: Arc<Lock>,
}

fn open_files(dir: &Path) -> OpenFiles {
    [STORE_FILE, WAL_FILE, LOCK_FILE].map(|name| {
        let metadata = std::fs::symlink_metadata(dir.join(name)).ok()?;
        Some((metadata.dev(), metadata.ino()))
    })
}

/// The store cannot be read, and never will: its files have other bytes than were written.
#[derive(Debug)]
pub struct Damaged;

impl fmt::Display for Damaged {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "The saved data of TeamTypeV is damaged")
    }
}

#[derive(Debug)]
pub struct Lock(File);

impl Drop for Lock {
    /// Not just closed: a program that is being started has all open files for a moment, and
    /// would keep the lock.
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

/// Another program has the store or the socket. It may let go soon.
#[derive(Debug)]
pub struct Busy(pub String);

impl fmt::Display for Busy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Busy {}

/// Whether another has the lock of the store in `dir` now.
pub(crate) fn is_locked(dir: &Path) -> Result<bool> {
    match File::create(dir.join(LOCK_FILE))?.try_lock() {
        Ok(()) => Ok(false),
        Err(TryLockError::WouldBlock) => Ok(true),
        Err(TryLockError::Error(error)) => Err(error.into()),
    }
}

/// The waits before it is believed that another TeamTypeV runs: 1.5 s in all.
const RELEASE_WAITS_MS: [u64; 5] = [50, 100, 200, 400, 750];

/// Whether `is_released` becomes true soon. A program that a killed daemon was starting has all its
/// open files for a moment more, so that its lock and its socket seem in use.
pub(crate) fn until_released(is_released: impl Fn() -> Result<bool>) -> Result<bool> {
    for wait_ms in RELEASE_WAITS_MS {
        if is_released()? {
            return Ok(true);
        }
        std::thread::sleep(Duration::from_millis(wait_ms));
    }
    is_released()
}

/// Whether the marker of a save is there that another process wrote: it holds the lock, or takes
/// it, to let go soon. One's own is no reason to wait: whoever has the lock then is not that save.
fn is_saved_by_another(dir: &Path) -> bool {
    let writer = std::fs::read_to_string(dir.join(SAVING_FILE));
    writer.is_ok_and(|writer| writer != std::process::id().to_string())
}

/// Only one program at a time uses the store in `dir`: the one that has this lock.
pub fn lock(base_dir: &Path, dir: &Path) -> Result<Arc<Lock>> {
    let lock = File::create(dir.join(LOCK_FILE))?;
    let take = || match lock.try_lock() {
        Ok(()) => Ok(true),
        Err(TryLockError::WouldBlock) => Ok(false),
        Err(TryLockError::Error(error)) => Err(anyhow::Error::from(error)),
    };
    let mut is_ours = until_released(take)?;
    // An editor's client saves a file: it lets go soon.
    let give_up = Instant::now() + MAX_OFFLINE_SAVE;
    while !is_ours && is_saved_by_another(dir) && Instant::now() < give_up {
        std::thread::sleep(Duration::from_millis(50));
        is_ours = take()?;
    }
    ensure!(
        is_ours,
        Busy(format!(
            "Another TeamTypeV already shares '{}'. Only one at a time can",
            base_dir.display()
        ))
    );
    Ok(Arc::new(Lock(lock)))
}

/// Removes the saved data, for a fresh start. What is staged stays.
///
/// # Errors
///
/// When another daemon has the store.
pub fn remove(base_dir: &Path) -> Result<()> {
    let dir = base_dir.join(sandbox::STORE_DIR);
    if !dir.exists() {
        return Ok(());
    }
    let _lock = lock(base_dir, &dir)?;
    discard(base_dir)
}

/// The same, by the daemon that has the store, right before it ends.
pub fn discard(base_dir: &Path) -> Result<()> {
    let dir = base_dir.join(sandbox::STORE_DIR);
    // The log first: SQLite would add a log to a store that it does not belong to.
    for name in [WAL_FILE, STORE_FILE] {
        match sandbox::remove_file(base_dir, &dir.join(name)) {
            Err(error) if !sandbox::is_not_found(&error) => return Err(error),
            _ => {}
        }
    }
    Ok(())
}

/// The saved document of `base_dir`, for `Document::try_load`, whether a daemon runs or not.
///
/// # Errors
///
/// When there is none, or it cannot be read.
pub fn read_document(base_dir: &Path) -> Result<Vec<u8>> {
    let dir = std::fs::canonicalize(base_dir)?.join(sandbox::STORE_DIR);
    if dir.is_file() {
        // An older program saved it, and no daemon of this version ran since.
        return sandbox::read_file(base_dir, &dir);
    }
    let flags = OpenFlags::SQLITE_OPEN_READ_ONLY
        | OpenFlags::SQLITE_OPEN_NO_MUTEX
        | OpenFlags::SQLITE_OPEN_NOFOLLOW;
    let connection = Connection::open_with_flags(dir.join(STORE_FILE), flags)?;
    connection.busy_timeout(Duration::from_secs(5))?;
    let mut changes = connection.prepare("SELECT bytes FROM change ORDER BY id")?;
    let changes = changes.query_map([], |row| row.get::<_, Vec<u8>>(0))?;
    Ok(changes.collect::<rusqlite::Result<Vec<_>>>()?.concat())
}

impl Store {
    /// Opens the store in the shared directory `base_dir`, or makes an empty one.
    ///
    /// # Errors
    ///
    /// When another daemon has it. Also when the store is of a newer version, [`Damaged`], or still
    /// to be converted from the files of an older program; changes nothing then.
    pub fn open(base_dir: &Path) -> Result<(Self, Saved)> {
        let dir = base_dir.join(sandbox::STORE_DIR);
        ensure!(
            !dir.is_file(),
            "'{}' was saved by an older TeamTypeV and is to be converted first",
            dir.display()
        );
        sandbox::create_dir_all(base_dir, &base_dir.join(sandbox::STAGED_DIR))?;
        let lock = lock(base_dir, &dir)?;
        Self::open_in(base_dir, &dir, lock).map_err(|error| match error.downcast_ref() {
            Some(rusqlite::Error::SqliteFailure(cause, _)) => match cause.code {
                ErrorCode::DatabaseCorrupt | ErrorCode::NotADatabase => error.context(Damaged),
                _ => error,
            },
            // Something is not there, or not what this version writes.
            Some(_) => error.context(Damaged),
            None => error,
        })
    }

    /// The store in the directory `dir`, which must be there.
    pub fn open_in(base_dir: &Path, dir: &Path, lock: Arc<Lock>) -> Result<(Self, Saved)> {
        // SQLite is told to follow no link, also none on the way to the base directory.
        let dir = std::fs::canonicalize(dir)?;
        let file = dir.join(STORE_FILE);
        let mut connection = Connection::open_with_flags(
            &file,
            OpenFlags::SQLITE_OPEN_READ_WRITE
                | OpenFlags::SQLITE_OPEN_CREATE
                | OpenFlags::SQLITE_OPEN_NO_MUTEX
                | OpenFlags::SQLITE_OPEN_NOFOLLOW,
        )?;
        let version: i32 = connection.query_row("PRAGMA user_version", [], |row| row.get(0))?;
        let application: i32 =
            connection.query_row("PRAGMA application_id", [], |row| row.get(0))?;
        let n_tables: i64 =
            connection.query_row("SELECT count(*) FROM sqlite_schema", [], |row| row.get(0))?;
        let is_new = version == 0 && application == 0 && n_tables == 0;
        if !is_new {
            ensure!(
                application == APPLICATION_ID,
                "'{}' is no TeamTypeV store",
                file.display()
            );
            // Versions 1 to 3 were never published.
            ensure!(
                version >= VERSION,
                "'{}' was made by a test version of TeamTypeV, which this one cannot read. Move '{}' away: the files are then shared as they are on the disk",
                file.display(),
                dir.display()
            );
            if version > VERSION {
                bail!(
                    "'{}' was made by a newer TeamTypeV; update this one",
                    file.display()
                );
            }
        }
        if is_new {
            // A saved key changes 2 or 3 pages, and each save writes them to the disk.
            connection.pragma_update(None, "page_size", 1024)?;
            connection.pragma_update(None, "auto_vacuum", "INCREMENTAL")?;
        }
        connection.pragma_update(None, "journal_mode", "WAL")?;
        // The log stays small; it is as long as the biggest save, and then cut again.
        connection.pragma_update(None, "wal_autocheckpoint", 512)?;
        connection.pragma_update(None, "journal_size_limit", 512 * 1024)?;
        // FULL: a peer or an editor may be told of a save as soon as it is done, and must not
        // know more than this computer after a power cut.
        connection.pragma_update(None, "synchronous", "FULL")?;
        // macOS: a plain `fsync` leaves the bytes in the disk's own memory.
        connection.pragma_update(None, "fullfsync", true)?;
        if is_new {
            // Older programs stop at this directory, and name it, but not the reason.
            sandbox::write_file(base_dir, &dir.join("README"), README.as_bytes())?;
            let transaction = connection.transaction()?;
            transaction.execute_batch(SCHEMA)?;
            transaction.pragma_update(None, "application_id", APPLICATION_ID)?;
            transaction.pragma_update(None, "user_version", VERSION)?;
            transaction.commit()?;
        }
        let mut store = Self {
            connection,
            base_dir: base_dir.to_path_buf(),
            open: [None; 3],
            dir,
            n_full_bytes: 0,
            n_added_bytes: 0,
            // Cleans with the first save.
            n_unclean_bytes: usize::MAX,
            is_other_boot: true,
            _lock: lock,
        };
        let saved = Saved {
            is_new,
            ..store.load()?
        };
        store.is_other_boot = saved.is_other_boot;
        // Reading made SQLite open its log.
        store.open = open_files(&store.dir);
        Ok((store, saved))
    }

    fn load(&mut self) -> Result<Saved> {
        let mut saved = Saved::default();
        let boot = self
            .connection
            .query_row("SELECT id FROM boot", [], |row| row.get::<_, String>(0))
            .optional()?;
        saved.is_other_boot = boot.is_none() || boot != boot_id();
        let mut changes = self
            .connection
            .prepare("SELECT bytes FROM change ORDER BY id")?;
        let mut rows = changes.query([])?;
        while let Some(row) = rows.next()? {
            let bytes = row.get_ref(0)?.as_blob()?;
            if saved.changes.is_empty() {
                self.n_full_bytes = bytes.len();
            } else {
                self.n_added_bytes += bytes.len();
            }
            saved.changes.extend_from_slice(bytes);
        }
        let from = |json: Option<String>| json.and_then(|json| Origin::from_json(&json));
        // A missing content would read as a missing file: better no store than that.
        let mut find = self
            .connection
            .prepare("SELECT bytes FROM content WHERE hash = ?")?;
        let mut unread = vec![];
        let mut content =
            |hash: Option<[u8; 32]>, from: &Option<Origin>, owner| -> Result<Content> {
                let Some(hash) = hash else {
                    return Ok(None);
                };
                if let Some(from) = from
                    && from.is_text()
                {
                    let heads = from.heads.clone();
                    unread.push(Unread { owner, hash, heads });
                    return Ok(Some(vec![]));
                }
                Ok(Some(find.query_row([hash], |row| row.get(0))?))
            };
        let mut files = self.connection.prepare(
            "SELECT path, base, elsewhere, new, staged, id, base_from, new_from, synced FROM file",
        )?;
        let mut rows = files.query([])?;
        while let Some(row) = rows.next()? {
            let path = RelativePath::try_new(row.get_ref(0)?.as_str()?)?;
            let (base_from, new_from) = (from(row.get(6)?), from(row.get(7)?));
            let base = content(row.get(1)?, &base_from, Owner::Base(path.clone()))?;
            let state = match row.get::<_, Option<i64>>(4)? {
                None => State::Clean { base },
                Some(name) => State::Intent {
                    base,
                    new: content(row.get(3)?, &new_from, Owner::New(path.clone()))?,
                    staged: Staged {
                        name: name.cast_unsigned(),
                        id: row.get::<_, i64>(5)?.cast_unsigned(),
                    },
                },
            };
            let entry = Entry {
                state,
                base_from,
                new_from,
                elsewhere: row.get(2)?,
                synced_ns: row.get(8)?,
            };
            saved.files.insert(path, entry);
        }
        let mut displaced = self
            .connection
            .prepare("SELECT name, path, base, base_from FROM displaced")?;
        let mut rows = displaced.query([])?;
        while let Some(row) = rows.next()? {
            let path = RelativePath::try_new(row.get_ref(1)?.as_str()?)?;
            let name = row.get::<_, i64>(0)?.cast_unsigned();
            let from = from(row.get(3)?);
            let base = content(row.get(2)?, &from, Owner::Displaced(name))?;
            saved.displaced.insert(name, Displaced { path, base, from });
        }
        saved.unread = unread;
        let mut applied = self
            .connection
            .prepare("SELECT session, n, at, version FROM applied")?;
        let mut rows = applied.query([])?;
        while let Some(row) = rows.next()? {
            let applied = Applied {
                n: row.get::<_, i64>(1)?.cast_unsigned(),
                at: row.get(2)?,
                // One that cannot be read is as one that is not known.
                version: (row.get::<_, Option<String>>(3)?)
                    .and_then(|json| serde_json::from_str(&json).ok()),
            };
            saved.applied.insert(row.get(0)?, applied);
        }
        Ok(saved)
    }

    /// Whether a save of `n_bytes` more should be `Changes::All`: the added changes outgrow the last
    /// full save, so that rewriting costs no more than what was written since. Added changes take
    /// far more time and memory to load.
    #[must_use]
    pub fn wants_all(&self, n_bytes: usize) -> bool {
        self.n_added_bytes + n_bytes > self.n_full_bytes.max(MIN_ADDED_BYTES)
    }

    #[cfg(test)]
    pub(crate) const fn n_added_bytes(&self) -> usize {
        self.n_added_bytes
    }

    /// Saves all of it or nothing. After an error it may still have been saved: save the same
    /// again. Writes each content that the store does not have yet, and waits for one `fsync`.
    pub fn save(&mut self, changed: &Changed) -> Result<()> {
        sandbox::io_point(&self.base_dir)?;
        self.check_is_open()?;
        let transaction = self.connection.transaction()?;
        let (n_full_bytes, n_added_bytes) = match changed.changes {
            Changes::Added(bytes) => (self.n_full_bytes, self.n_added_bytes + bytes.len()),
            Changes::All(bytes) => {
                transaction.execute("DELETE FROM change", [])?;
                (bytes.len(), 0)
            }
        };
        let (Changes::Added(bytes) | Changes::All(bytes)) = changed.changes;
        if !bytes.is_empty() {
            transaction.execute("INSERT INTO change (bytes) VALUES (?)", [bytes])?;
        }
        let mut n_unclean = self.n_unclean_bytes;
        let json = |from: &Option<Origin>| from.as_ref().map(Origin::to_json);
        for (path, entry) in &changed.files {
            let path = path.display().to_string();
            let (base, new, staged) = match &entry.state {
                State::Clean { base: None } => {
                    transaction.execute("DELETE FROM file WHERE path = ?", [path])?;
                    continue;
                }
                State::Clean { base } => (base, &None, None),
                State::Intent { base, new, staged } => (base, new, Some(staged)),
            };
            transaction.execute(
                // Not `OR REPLACE`: that writes the index too, for each key that somebody types.
                "INSERT INTO file VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT (path) DO UPDATE SET
                    base = excluded.base, elsewhere = excluded.elsewhere,
                    base_from = excluded.base_from, new = excluded.new,
                    new_from = excluded.new_from, staged = excluded.staged, id = excluded.id,
                    synced = excluded.synced",
                params![
                    path,
                    put(&transaction, base, entry.base_from.as_ref(), &mut n_unclean)?,
                    entry.elsewhere,
                    json(&entry.base_from),
                    put(&transaction, new, entry.new_from.as_ref(), &mut n_unclean)?,
                    json(&entry.new_from),
                    staged.map(|staged| staged.name.cast_signed()),
                    staged.map(|staged| staged.id.cast_signed()),
                    entry.synced_ns,
                ],
            )?;
        }
        for (name, displaced) in &changed.displaced {
            let name = name.cast_signed();
            if let Some(Displaced { path, base, from }) = displaced {
                transaction.execute(
                    "INSERT OR REPLACE INTO displaced VALUES (?, ?, ?, ?)",
                    params![
                        name,
                        path.display().to_string(),
                        put(&transaction, base, from.as_ref(), &mut n_unclean)?,
                        json(from)
                    ],
                )?;
            } else {
                transaction.execute("DELETE FROM displaced WHERE name = ?", [name])?;
            }
        }
        for (session, applied) in &changed.applied {
            if let Some(Applied { n, at, version }) = applied {
                let version = version.as_ref().map(serde_json::to_string).transpose()?;
                transaction.execute(
                    "INSERT OR REPLACE INTO applied VALUES (?, ?, ?, ?)",
                    params![session, n.cast_signed(), at, version],
                )?;
            } else {
                transaction.execute("DELETE FROM applied WHERE session = ?", [session])?;
            }
        }
        let ends_other_boot = self.is_other_boot && changed.ends_other_boot;
        if ends_other_boot && let Some(id) = boot_id() {
            transaction.execute("DELETE FROM boot", [])?;
            transaction.execute("INSERT INTO boot VALUES (?)", [id])?;
        }
        let cleans = n_unclean > MIN_ADDED_BYTES;
        if cleans {
            n_unclean = 0;
            transaction.execute(
                "DELETE FROM content WHERE hash NOT IN (
                    SELECT base FROM file WHERE base IS NOT NULL
                    UNION SELECT new FROM file WHERE new IS NOT NULL
                    UNION SELECT base FROM displaced WHERE base IS NOT NULL)",
                [],
            )?;
        }
        if cleans || matches!(changed.changes, Changes::All(_)) {
            give_back(&transaction)?;
        }
        transaction.commit().context("Could not save the store")?;
        // Also afterwards: only what is in the files with these names is saved.
        self.check_is_open()?;
        self.n_unclean_bytes = n_unclean;
        self.is_other_boot &= !ends_other_boot;
        (self.n_full_bytes, self.n_added_bytes) = (n_full_bytes, n_added_bytes);
        sandbox::mid_point(&self.base_dir)
    }

    fn check_is_open(&self) -> Result<()> {
        ensure!(
            self.open.iter().all(Option::is_some) && open_files(&self.dir) == self.open,
            "The files in '{}' were removed or replaced. Nothing can be saved until TeamTypeV is \
             started again",
            self.dir.display()
        );
        Ok(())
    }
}

/// Another one after each start of the computer. `None`: the system does not tell.
#[cfg(not(test))]
fn boot_id() -> Option<String> {
    let id = if cfg!(target_vendor = "apple") {
        let mut ask = crate::exec::sysctl();
        let output = ask.args(["-n", "kern.bootsessionuuid"]).output().ok()?;
        String::from_utf8(output.stdout).ok()?
    } else {
        std::fs::read_to_string("/proc/sys/kernel/random/boot_id").ok()?
    };
    Some(id.trim().to_string()).filter(|id| !id.is_empty())
}

/// A file whose content was written after this time (ns), by the clock of the files, was written since
/// the computer was started. `None`: the system does not tell.
///
/// A minute later than the start: a file system can finish at its start what the power cut
/// interrupted, and the clock may be a little wrong. Without a clock of its own a computer sets it
/// forward once it has a network: what changed before that seems older than the start.
#[cfg(not(test))]
pub fn boot_ns() -> Option<i128> {
    const MARGIN_SECS: i128 = 60;
    let secs = if cfg!(target_vendor = "apple") {
        // { sec = 1767000000, usec = 123456 } Mon Dec 29 ...
        let mut ask = crate::exec::sysctl();
        let output = ask.args(["-n", "kern.boottime"]).output().ok()?;
        let text = String::from_utf8(output.stdout).ok()?;
        let secs = text.split_once("sec = ")?.1.split_once(',')?.0;
        secs.trim().parse::<i128>().ok()?
    } else {
        let stat = std::fs::read_to_string("/proc/stat").ok()?;
        let secs = stat.lines().find_map(|line| line.strip_prefix("btime "))?;
        secs.trim().parse().ok()?
    };
    Some((secs + MARGIN_SECS) * 1_000_000_000)
}

#[cfg(test)]
thread_local! {
    static N_BOOTS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    static BOOT_NS: std::cell::Cell<Option<i128>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub fn boot_ns() -> Option<i128> {
    BOOT_NS.get()
}

#[cfg(test)]
#[expect(clippy::unnecessary_wraps, reason = "as the real one")]
fn boot_id() -> Option<String> {
    Some(N_BOOTS.get().to_string())
}

/// As if the computer was started again. Changes of files before and after it have other times.
#[cfg(test)]
pub fn boot_again() {
    // The clock of the files ticks every 4 ms.
    const TICK: Duration = Duration::from_millis(10);
    N_BOOTS.set(N_BOOTS.get() + 1);
    std::thread::sleep(TICK);
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    BOOT_NS.set(now.ok().map(|now| now.as_nanos().cast_signed()));
    std::thread::sleep(TICK);
}

/// Gives the hash of the content, and saves its bytes if the document cannot give them. `n_bytes`: how
/// many were saved since the last cleaning.
fn put(
    transaction: &Transaction,
    content: &Content,
    from: Option<&Origin>,
    n_bytes: &mut usize,
) -> Result<Option<[u8; 32]>> {
    let Some(bytes) = content else {
        return Ok(None);
    };
    let hash: [u8; 32] = blake3::hash(bytes).into();
    if !from.is_some_and(Origin::is_text) {
        let n = transaction.execute(
            "INSERT OR IGNORE INTO content VALUES (?, ?)",
            params![hash, bytes],
        )?;
        *n_bytes = n_bytes.saturating_add(n * bytes.len());
    }
    Ok(Some(hash))
}

/// Makes the file smaller, if much of it is unused.
fn give_back(transaction: &Transaction) -> Result<()> {
    let ask = |what: &str| -> rusqlite::Result<i64> {
        transaction.query_row(&format!("PRAGMA {what}"), [], |row| row.get(0))
    };
    let (n_pages, n_free) = (ask("page_count")?, ask("freelist_count")?);
    if n_free * ask("page_size")? > MIN_ADDED_BYTES as i64 && 2 * n_free > n_pages {
        let mut vacuum = transaction.prepare("PRAGMA incremental_vacuum")?;
        let mut rows = vacuum.query([])?;
        while rows.next()?.is_some() {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder() -> tempfile::TempDir {
        tempfile::tempdir().expect("a folder")
    }

    /// As for the socket, see `editor`: a child that does not run its program yet has the lock.
    #[test]
    fn a_lock_that_a_killed_daemon_leaves_for_a_moment_refuses_nobody() {
        let dir = folder();
        let left_locked = lock(dir.path(), dir.path()).expect("the first lock");
        let released = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(200));
            drop(left_locked);
        });
        let _lock = lock(dir.path(), dir.path()).expect("nobody shares the folder");
        released.join().expect("released");
        lock(dir.path(), dir.path()).expect_err("it is shared now");
    }

    fn entries() -> HashMap<RelativePath, Entry> {
        let staged = Staged {
            name: u64::MAX,
            id: u64::MAX - 1,
        };
        let removal = Staged { name: 7, id: 0 };
        let clean = |base| State::Clean { base: Some(base) };
        let intent = |base, new, staged| State::Intent { base, new, staged };
        HashMap::from(
            [
                ("clean ü\n", clean(vec![0xff, 0]), true),
                ("empty", clean(vec![]), false),
                ("new", intent(None, Some(vec![]), staged), false),
                ("gone", intent(Some(vec![1]), None, removal), false),
            ]
            .map(|(path, state, elsewhere)| {
                let mut entry = Entry {
                    state,
                    elsewhere,
                    ..Entry::NEW
                };
                if elsewhere {
                    let mut changes = TextDelta::default();
                    changes.retain(1);
                    changes.insert("ü\"\n");
                    changes.delete(2);
                    let heads = vec![ChangeHash([7; 32]), ChangeHash([200; 32])];
                    entry.base_from = Some(Origin { heads, changes });
                    entry.new_from = Some(Origin::text_at(vec![]));
                }
                (RelativePath::new(path), entry)
            }),
        )
    }

    #[expect(clippy::unnecessary_wraps)]
    fn at(n: u64) -> Option<Applied> {
        Some(Applied {
            n,
            at: 7,
            version: None,
        })
    }

    fn changes(changes: Changes) -> Changed {
        Changed {
            changes,
            files: vec![],
            displaced: vec![],
            applied: vec![],
            ends_other_boot: true,
        }
    }

    #[test]
    fn a_store_gives_back_what_was_saved() {
        let dir = folder();
        let entries = entries();
        let displaced = Displaced {
            path: RelativePath::new("d"),
            base: Some(vec![1]),
            from: Some(Origin {
                heads: vec![ChangeHash([1; 32])],
                changes: TextDelta(vec![TextOp::Insert("\u{1}".into())]),
            }),
        };
        {
            let (mut store, saved) = Store::open(dir.path()).expect("opens");
            assert!(saved.is_new && saved.changes.is_empty() && saved.files.is_empty());
            store
                .save(&Changed {
                    files: entries.iter().collect(),
                    displaced: vec![(3, Some(&displaced)), (u64::MAX, Some(&displaced))],
                    applied: vec![("s", at(1)), ("t", at(u64::MAX))],
                    ..changes(Changes::Added(b"ab"))
                })
                .expect("saves");
            let gone = vec![(3, None)];
            let applied = vec![("s", at(2))];
            let changed = Changed {
                displaced: gone,
                applied,
                ..changes(Changes::Added(b"c"))
            };
            store.save(&changed).expect("saves");
            store.n_unclean_bytes = usize::MAX;
            store
                .save(&changes(Changes::Added(b"")))
                .expect("saves and cleans up");
        }
        let (mut store, saved) = Store::open(dir.path()).expect("opens");
        assert!(!saved.is_new);
        assert_eq!(saved.changes, b"abc");
        assert_eq!(saved.files, entries);
        assert_eq!(saved.displaced, HashMap::from([(u64::MAX, displaced)]));
        assert_eq!(
            saved.applied,
            HashMap::from([("s".into(), 2), ("t".into(), u64::MAX)].map(|(s, n)| (
                s,
                Applied {
                    n,
                    at: 7,
                    version: None
                }
            )))
        );
        let files = entries.keys().map(|path| (path, &Entry::NEW)).collect();
        store
            .save(&Changed {
                files,
                displaced: vec![(u64::MAX, None)],
                ..changes(Changes::All(b"d"))
            })
            .expect("saves");
        store.n_unclean_bytes = usize::MAX;
        store
            .save(&changes(Changes::Added(b"")))
            .expect("saves and cleans up");
        let n_contents: i64 = store
            .connection
            .query_row("SELECT count(*) FROM content", [], |row| row.get(0))
            .expect("counted");
        assert_eq!(n_contents, 0);
        drop(store);
        let (_, saved) = Store::open(dir.path()).expect("opens");
        assert_eq!(saved.changes, b"d");
        assert!(saved.files.is_empty() && saved.displaced.is_empty());
    }

    /// A disk without space for it: nothing of the save is there, and the next one works.
    #[test]
    fn a_full_disk_saves_all_or_nothing() {
        let dir = folder();
        let (mut store, _) = Store::open(dir.path()).expect("opens");
        let small = Changed {
            applied: vec![("s", at(1))],
            ..changes(Changes::Added(b"a"))
        };
        store.save(&small).expect("saves");
        store
            .connection
            .pragma_update(None, "max_page_count", 16)
            .expect("limited");
        let state = State::Clean {
            base: Some(vec![1; 1_000_000]),
        };
        let (path, big) = (
            RelativePath::new("big"),
            Entry {
                state,
                ..Entry::NEW
            },
        );
        store
            .save(&Changed {
                files: vec![(&path, &big)],
                applied: vec![("s", at(2))],
                ..changes(Changes::Added(b"b"))
            })
            .expect_err("the disk is full");
        store.save(&changes(Changes::Added(b"c"))).expect("saves");
        drop(store);
        let (_, saved) = Store::open(dir.path()).expect("opens");
        assert_eq!(saved.changes, b"ac");
        assert!(saved.files.is_empty());
        assert_eq!(
            saved.applied,
            HashMap::from([(
                "s".into(),
                Applied {
                    n: 1,
                    at: 7,
                    version: None
                }
            )])
        );
    }

    /// A text that the document has is not saved again, only which one it is.
    #[test]
    fn a_text_of_the_document_is_found_there() {
        let dir = folder();
        let path = RelativePath::new("f");
        let mut doc = Document::default();
        let mut text_at = |text: &str| {
            doc.set_file(document::Content::String(text.into()), &path);
            Origin::text_at(doc.get_heads())
        };
        let (old, new) = (text_at("old"), text_at("new"));
        text_at("newer");
        let content = |text: &str| Some(text.as_bytes().to_vec());
        let entry = Entry {
            state: State::Intent {
                base: content("old"),
                new: content("new"),
                staged: Staged { name: 1, id: 2 },
            },
            base_from: Some(old.clone()),
            new_from: Some(new),
            ..Entry::NEW
        };
        let displaced = Displaced {
            path: path.clone(),
            base: content("old"),
            from: Some(old),
        };
        let (mut store, _) = Store::open(dir.path()).expect("opens");
        let changed = Changed {
            files: vec![(&path, &entry)],
            displaced: vec![(3, Some(&displaced))],
            ..changes(Changes::Added(b""))
        };
        store.save(&changed).expect("saves");
        let count = "SELECT count(*) FROM content";
        let n: i64 = (store.connection.query_row(count, [], |row| row.get(0))).expect("counted");
        assert_eq!(n, 0);
        drop(store);
        let (store, mut saved) = Store::open(dir.path()).expect("opens");
        saved.find_contents(&doc).expect("there");
        assert_eq!(saved.files[&path], entry);
        assert_eq!(saved.displaced[&3], displaced);
        drop(store);
        let (_store, mut saved) = Store::open(dir.path()).expect("opens");
        let others = Document::default();
        saved
            .find_contents(&others)
            .expect_err("a base that nobody knows");
    }

    #[test]
    fn other_stores_are_refused_and_left_alone() {
        let dir = folder();
        let file = dir.path().join(sandbox::STORE_DIR).join(STORE_FILE);
        drop(Store::open(dir.path()).expect("opens"));
        let set = |sql: &str| {
            Connection::open(&file)
                .expect("opens")
                .execute_batch(sql)
                .expect("works");
            let before = std::fs::read(&file).expect("there");
            let error = Store::open(dir.path()).expect_err("refused").to_string();
            assert_eq!(before, std::fs::read(&file).expect("there"));
            error
        };
        assert!(set(&format!("PRAGMA user_version = {}", VERSION + 1)).contains("newer"));
        assert!(set("PRAGMA user_version = 1").contains("test version"));
        assert!(set("PRAGMA application_id = 1").contains("no TeamTypeV store"));
        std::fs::write(&file, vec![b'x'; 5000]).expect("written");
        Store::open(dir.path()).expect_err("damaged");
        let old = folder();
        std::fs::create_dir(old.path().join(".teamtypev")).expect("made");
        std::fs::write(old.path().join(sandbox::STORE_DIR), b"document").expect("written");
        let error = Store::open(old.path())
            .expect_err("to be converted")
            .to_string();
        assert!(error.contains("older"), "{error}");
    }

    /// Without its log, or with another store in its place, SQLite would say that it saved.
    #[test]
    fn a_store_without_its_files_saves_nothing() {
        for name in [STORE_FILE, WAL_FILE, LOCK_FILE] {
            let dir = folder();
            let (mut store, _) = Store::open(dir.path()).expect("opens");
            store.save(&changes(Changes::Added(b"a"))).expect("saves");
            let file = dir.path().join(sandbox::STORE_DIR).join(name);
            std::fs::remove_file(&file).expect("removed");
            store
                .save(&changes(Changes::Added(b"b")))
                .expect_err("gone");
            std::fs::write(&file, b"").expect("another one");
            store
                .save(&changes(Changes::Added(b"b")))
                .expect_err("another one");
        }
    }
    /// The save that wrote the marker must not wait for a daemon that got the lock first.
    #[test]
    fn nobody_waits_for_their_own_save() {
        let directory = tempfile::tempdir().expect("a directory");
        let dir = directory.path();
        let held = File::create(dir.join(LOCK_FILE)).expect("the lock file");
        held.try_lock().expect("locked");
        std::fs::write(dir.join(SAVING_FILE), std::process::id().to_string()).expect("the marker");
        let started = Instant::now();
        assert!(lock(dir, dir).is_err_and(|error| error.is::<Busy>()));
        assert!(started.elapsed() < MAX_OFFLINE_SAVE / 2);
    }
}
