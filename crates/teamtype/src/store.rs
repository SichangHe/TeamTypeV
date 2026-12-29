// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! What the daemon knows, saved in one SQLite file: the document's changes, the state of each
//! file (`file_core::State`), and how far each editor's edits are applied. One save is one
//! transaction, so all of it is from the same moment. Design: `docs/file-store.md`.
//!
//! A finished save survives a killed process and a power cut: one `fsync` per save.

use std::collections::HashMap;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use rusqlite::{Connection, OpenFlags, OptionalExtension, params};

use crate::file_core::{Staged, State};
use crate::path::RelativePath;
use crate::sandbox;

const STORE_FILE: &str = "store";
/// `TTyV`, in the file's header: another program's SQLite file is not taken for a store.
const APPLICATION_ID: i32 = 0x5454_7956;
/// Counts up when an older program could no longer read the store correctly.
const VERSION: i32 = 1;
const SCHEMA: &str = "
    CREATE TABLE change (id INTEGER PRIMARY KEY, bytes BLOB NOT NULL) STRICT;
    CREATE TABLE file (
        path TEXT PRIMARY KEY,
        base BLOB,       -- NULL: no file
        new BLOB,        -- NULL: the file is to go; meaningless without staged
        staged INTEGER,  -- name of the staged file; NULL: the state is Clean
        inode INTEGER    -- of the staged file
    ) STRICT;
    CREATE TABLE home (device INTEGER NOT NULL, inode INTEGER NOT NULL) STRICT;  -- one row
    CREATE TABLE applied (session TEXT PRIMARY KEY, n INTEGER NOT NULL) STRICT, WITHOUT ROWID;
";

/// Everything a store has.
#[derive(Debug, Default)]
pub struct Saved {
    /// For `Document::try_load`; empty in a new store.
    pub changes: Vec<u8>,
    pub files: HashMap<RelativePath, State>,
    /// The number of the last applied edit of each editor session.
    pub applied: HashMap<String, u64>,
    /// The directory of the staged files is not the one of the last save: the shared directory was
    /// copied or restored, and inode numbers in the states mean nothing.
    pub copied: bool,
}

/// The document's part of a save.
#[derive(Debug, Clone, Copy)]
pub enum Changes<'a> {
    /// `Document::save_incremental` since the last save.
    Added(&'a [u8]),
    /// `Document::save`, in place of everything saved before.
    All(&'a [u8]),
}

#[derive(Debug)]
pub struct Store {
    connection: Connection,
    base_dir: PathBuf,
    file: PathBuf,
    /// The file that `connection` has open: a store deleted meanwhile would take saves for nothing.
    id: Option<(u64, u64)>,
    /// The directory of the staged files, until it is saved.
    new_home: Option<(u64, u64)>,
    n_full_bytes: usize,
    n_added_bytes: usize,
}

fn file_id(path: &Path) -> Option<(u64, u64)> {
    let metadata = std::fs::symlink_metadata(path).ok()?;
    Some((metadata.dev(), metadata.ino()))
}

impl Store {
    /// Opens the store in the shared directory `base_dir`, or makes an empty one.
    ///
    /// # Errors
    ///
    /// Also when the store is of a newer version, damaged, or still to be converted from the
    /// files of an older program. Changes nothing then.
    pub fn open(base_dir: &Path) -> Result<(Self, Saved)> {
        // SQLite is told to follow no link, also none on the way to the base directory.
        let dir = std::fs::canonicalize(base_dir)?.join(sandbox::STORE_DIR);
        ensure!(
            !dir.is_file(),
            "'{}' was saved by an older TeamTypeV and is to be converted first",
            dir.display()
        );
        sandbox::create_dir_all(base_dir, &base_dir.join(sandbox::STAGED_DIR))?;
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
            if version > VERSION {
                bail!(
                    "'{}' was made by a newer TeamTypeV; update this one",
                    file.display()
                );
            }
        }
        connection.pragma_update(None, "journal_mode", "WAL")?;
        // FULL: a peer or an editor may be told of a save as soon as it is done, and must not
        // know more than this computer after a power cut.
        connection.pragma_update(None, "synchronous", "FULL")?;
        // macOS: a plain `fsync` leaves the bytes in the disk's own memory.
        connection.pragma_update(None, "fullfsync", true)?;
        if is_new {
            let transaction = connection.transaction()?;
            transaction.execute_batch(SCHEMA)?;
            transaction.pragma_update(None, "application_id", APPLICATION_ID)?;
            transaction.pragma_update(None, "user_version", VERSION)?;
            transaction.commit()?;
        }
        let mut store = Self {
            connection,
            base_dir: base_dir.to_path_buf(),
            id: file_id(&file),
            file,
            new_home: None,
            n_full_bytes: 0,
            n_added_bytes: 0,
        };
        let mut saved = store.load()?;
        let home = file_id(&dir.join("staged"));
        let saved_home = store
            .connection
            .query_row("SELECT device, inode FROM home", [], |row| {
                Ok((
                    row.get::<_, i64>(0)?.cast_unsigned(),
                    row.get::<_, i64>(1)?.cast_unsigned(),
                ))
            })
            .optional()?;
        if saved_home != home {
            saved.copied = true;
            store.new_home = home;
        }
        Ok((store, saved))
    }

    fn load(&mut self) -> Result<Saved> {
        let mut saved = Saved::default();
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
        let mut files = self
            .connection
            .prepare("SELECT path, base, new, staged, inode FROM file")?;
        let mut rows = files.query([])?;
        while let Some(row) = rows.next()? {
            let path = RelativePath::try_new(row.get_ref(0)?.as_str()?)?;
            let base = row.get(1)?;
            let state = match row.get::<_, Option<i64>>(3)? {
                None => State::Clean { base },
                Some(name) => State::Intent {
                    base,
                    new: row.get(2)?,
                    staged: Staged {
                        name: name.cast_unsigned(),
                        id: row.get::<_, Option<i64>>(4)?.map(i64::cast_unsigned),
                    },
                },
            };
            saved.files.insert(path, state);
        }
        let mut applied = self.connection.prepare("SELECT session, n FROM applied")?;
        let mut rows = applied.query([])?;
        while let Some(row) = rows.next()? {
            saved
                .applied
                .insert(row.get(0)?, row.get::<_, i64>(1)?.cast_unsigned());
        }
        Ok(saved)
    }

    /// Whether the next save should be `Changes::All`: the added changes outgrew the last full
    /// save, so that rewriting costs no more than what was written since.
    #[must_use]
    pub fn wants_all(&self) -> bool {
        const MIN_ADDED_BYTES: usize = 256 * 1024;
        self.n_added_bytes > self.n_full_bytes.max(MIN_ADDED_BYTES)
    }

    /// Saves all of it or nothing. After an error it may still have been saved: save the same
    /// again. Writes the two contents of each file, and waits for one `fsync`.
    pub fn save<'a>(
        &mut self,
        changes: Changes,
        files: impl IntoIterator<Item = (&'a RelativePath, &'a State)>,
        applied: impl IntoIterator<Item = (&'a str, u64)>,
    ) -> Result<()> {
        sandbox::io_point(&self.base_dir)?;
        ensure!(
            self.id.is_some() && file_id(&self.file) == self.id,
            "'{}' was removed or replaced",
            self.file.display()
        );
        let transaction = self.connection.transaction()?;
        if let Some((device, inode)) = self.new_home {
            transaction.execute("DELETE FROM home", [])?;
            transaction.execute(
                "INSERT INTO home VALUES (?, ?)",
                [device.cast_signed(), inode.cast_signed()],
            )?;
        }
        let (n_full_bytes, n_added_bytes) = match changes {
            Changes::Added(bytes) => (self.n_full_bytes, self.n_added_bytes + bytes.len()),
            Changes::All(bytes) => {
                transaction.execute("DELETE FROM change", [])?;
                (bytes.len(), 0)
            }
        };
        let (Changes::Added(bytes) | Changes::All(bytes)) = changes;
        if !bytes.is_empty() {
            transaction.execute("INSERT INTO change (bytes) VALUES (?)", [bytes])?;
        }
        for (path, state) in files {
            let path = path.display().to_string();
            let (base, new, staged) = match state {
                State::Clean { base: None } => {
                    transaction.execute("DELETE FROM file WHERE path = ?", [path])?;
                    continue;
                }
                State::Clean { base } => (base, &None, None),
                State::Intent { base, new, staged } => (base, new, Some(staged)),
            };
            transaction.execute(
                "INSERT OR REPLACE INTO file VALUES (?, ?, ?, ?, ?)",
                params![
                    path,
                    base,
                    new,
                    staged.map(|staged| staged.name.cast_signed()),
                    staged.and_then(|staged| staged.id).map(u64::cast_signed),
                ],
            )?;
        }
        for (session, n) in applied {
            transaction.execute(
                "INSERT OR REPLACE INTO applied VALUES (?, ?)",
                params![session, n.cast_signed()],
            )?;
        }
        transaction.commit().context("Could not save the store")?;
        (self.n_full_bytes, self.n_added_bytes) = (n_full_bytes, n_added_bytes);
        self.new_home = None;
        sandbox::mid_point(&self.base_dir)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder() -> tempfile::TempDir {
        tempfile::tempdir().expect("a folder")
    }

    fn states() -> HashMap<RelativePath, State> {
        let staged = Staged {
            name: u64::MAX,
            id: Some(u64::MAX - 1),
        };
        let removal = Staged { name: 7, id: None };
        HashMap::from([
            (
                RelativePath::new("clean ü\n"),
                State::Clean {
                    base: Some(vec![0xff, 0]),
                },
            ),
            (
                RelativePath::new("empty"),
                State::Clean { base: Some(vec![]) },
            ),
            (
                RelativePath::new("new"),
                State::Intent {
                    base: None,
                    new: Some(vec![]),
                    staged,
                },
            ),
            (
                RelativePath::new("gone"),
                State::Intent {
                    base: Some(vec![1]),
                    new: None,
                    staged: removal,
                },
            ),
        ])
    }

    #[test]
    fn a_store_gives_back_what_was_saved() {
        let dir = folder();
        let states = states();
        {
            let (mut store, saved) = Store::open(dir.path()).expect("opens");
            assert!(saved.changes.is_empty() && saved.files.is_empty() && saved.applied.is_empty());
            store
                .save(Changes::Added(b"ab"), &states, [("s", 1), ("t", u64::MAX)])
                .expect("saves");
            store
                .save(Changes::Added(b"c"), [], [("s", 2)])
                .expect("saves");
        }
        let (mut store, saved) = Store::open(dir.path()).expect("opens");
        assert_eq!(saved.changes, b"abc");
        assert_eq!(saved.files, states);
        assert_eq!(
            saved.applied,
            HashMap::from([("s".into(), 2), ("t".into(), u64::MAX)])
        );
        let unseen = State::Clean { base: None };
        store
            .save(
                Changes::All(b"d"),
                states.keys().map(|path| (path, &unseen)),
                [],
            )
            .expect("saves");
        drop(store);
        let (_, saved) = Store::open(dir.path()).expect("opens");
        assert_eq!(saved.changes, b"d");
        assert!(saved.files.is_empty());
    }

    /// A disk without space for it: nothing of the save is there, and the next one works.
    #[test]
    fn a_full_disk_saves_all_or_nothing() {
        let dir = folder();
        let (mut store, _) = Store::open(dir.path()).expect("opens");
        store
            .save(Changes::Added(b"a"), [], [("s", 1)])
            .expect("saves");
        store
            .connection
            .pragma_update(None, "max_page_count", 12)
            .expect("limited");
        let big = State::Clean {
            base: Some(vec![1; 1_000_000]),
        };
        let path = RelativePath::new("big");
        store
            .save(Changes::Added(b"b"), [(&path, &big)], [("s", 2)])
            .expect_err("the disk is full");
        store.save(Changes::Added(b"c"), [], []).expect("saves");
        drop(store);
        let (_, saved) = Store::open(dir.path()).expect("opens");
        assert_eq!(saved.changes, b"ac");
        assert!(saved.files.is_empty());
        assert_eq!(saved.applied, HashMap::from([("s".into(), 1)]));
    }

    #[test]
    fn other_stores_are_refused_and_left_alone() {
        let dir = folder();
        let file = dir.path().join(sandbox::STORE_DIR).join(STORE_FILE);
        drop(Store::open(dir.path()).expect("opens"));
        let set = |sql| {
            Connection::open(&file)
                .expect("opens")
                .execute_batch(sql)
                .expect("works");
            let before = std::fs::read(&file).expect("there");
            let error = Store::open(dir.path()).expect_err("refused").to_string();
            assert_eq!(before, std::fs::read(&file).expect("there"));
            error
        };
        assert!(set("PRAGMA user_version = 2").contains("newer"));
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
}
