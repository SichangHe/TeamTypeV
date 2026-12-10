// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 axelmartensson <axel.martensson@hotmail.com>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! 👮🚨🚓
//! The functions in this module are supposed to prevent file I/O outside the base directory.
//! All our file I/O should go through them.
//!
//! Two layers:
//! - [`Disk`] has a few primitive operations, each one step of the disk (read a whole file, create,
//!   write, append, rename, exchange, unlink, list, stat, make a directory) on a [`Rel`], a path
//!   below the base directory. [`RealDisk`] does them with `openat` chains that follow no symlink;
//!   the in-memory disk of the simulation tests (`sim_disk`) does them on a tree.
//! - The multi-step algorithms (replace a file keeping what it displaced, remove a file keeping
//!   what was removed, put it back, ...) are provided methods of [`Disk`], written once over the
//!   primitives. A daemon on either disk runs the same algorithm text, and in tests every
//!   primitive is a point where a fault can be injected ([`Faulted`], [`fault`]).
//!
//! Why composing safe primitives loses nothing the old code, which held directory handles across
//! the steps of one operation, guaranteed:
//! - Escaping the base directory is a property of one system call. Every primitive opens the base
//!   directory, then each name of a [`Rel`] (only plain names: no `..`, no root) with `O_NOFOLLOW`,
//!   and acts on the last name through the handle of the directory just opened. Whatever another
//!   program renames or replaces, a call can only reach what is below the base directory at that
//!   moment. A sequence of calls that each stay inside stays inside.
//! - What a held handle added is that the later steps act in the very directory of the earlier
//!   ones. Now a later step finds the directory by its name again. If another program moved or
//!   replaced a directory meanwhile, the step acts in whatever is below that name now, or fails
//!   (the staged file in `.teamtypev` is then the only copy and stays; `restore_removed` and
//!   `recover_displaced` find it after a restart). Neither can write outside, nor read through a
//!   symlink: reading what was moved aside is `read` with `O_NOFOLLOW`, as before.
//! - Strictly more is confined than before: the staged and taken files in `.teamtypev` used to be
//!   made and moved by absolute path, which follows a symlink put in place of `.teamtypev`.
//! - A path that the daemon names as an absolute path is checked and canonicalized once per
//!   operation ([`Disk::relative`], the check of the old code), including that a path that reaches
//!   the shared directory through a symlink inside it is accepted; the primitives never see an
//!   absolute path.

use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{Read, Write};
use std::os::fd::OwnedFd;
use std::os::unix::fs::PermissionsExt;
use std::path::{Component, Path, PathBuf};

use anyhow::bail;
use anyhow::{Context, Result};
use ignore::WalkBuilder;
use path_clean::PathClean;
use rand::RngExt;
use rustix::fs::{AtFlags, CWD, Mode, OFlags};

use crate::config::AppConfig;

/// Where in a daemon's disk access tests can inject a fault: before each primitive.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Point {
    /// Before a change of the disk.
    Change,
    /// Before a look at the disk.
    Look,
}

/// What kind of failure a disk operation had, as far as the algorithms tell them apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    NotFound,
    Exists,
    /// A fault injected by a test.
    Injected,
    Other,
}

/// A failed primitive.
#[derive(Debug)]
pub struct DiskError {
    pub kind: Kind,
    message: String,
}

impl DiskError {
    pub fn new(kind: Kind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }

    pub fn other(message: impl Into<String>) -> Self {
        Self::new(Kind::Other, message)
    }
}

impl std::fmt::Display for DiskError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for DiskError {}

impl From<rustix::io::Errno> for DiskError {
    fn from(errno: rustix::io::Errno) -> Self {
        let kind = match errno {
            rustix::io::Errno::NOENT => Kind::NotFound,
            rustix::io::Errno::EXIST => Kind::Exists,
            _ => Kind::Other,
        };
        Self::new(kind, errno.to_string())
    }
}

impl From<std::io::Error> for DiskError {
    fn from(error: std::io::Error) -> Self {
        let kind = match error.kind() {
            std::io::ErrorKind::NotFound => Kind::NotFound,
            std::io::ErrorKind::AlreadyExists => Kind::Exists,
            _ => Kind::Other,
        };
        Self::new(kind, error.to_string())
    }
}

pub type DiskResult<T> = std::result::Result<T, DiskError>;

/// A path below the base directory, as plain names: never `..`, `.`, a root or a prefix, so that
/// no primitive can be asked to leave the base directory. The empty path is the base directory.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Rel(PathBuf);

impl Rel {
    pub fn new(path: &Path) -> DiskResult<Self> {
        if path
            .components()
            .all(|component| matches!(component, Component::Normal(_)))
        {
            Ok(Self(path.to_path_buf()))
        } else {
            Err(DiskError::other(format!(
                "`{}` is not a path of plain names",
                path.display()
            )))
        }
    }

    /// The base directory itself.
    pub fn root() -> Self {
        Self(PathBuf::new())
    }

    /// The directory of the daemon's own files.
    pub fn metadata() -> Self {
        Self(PathBuf::from(".teamtypev"))
    }

    pub fn join(&self, name: impl AsRef<std::ffi::OsStr>) -> DiskResult<Self> {
        Self::new(&self.0.join(name.as_ref()))
    }

    /// `None` for the base directory itself.
    pub fn parent(&self) -> Option<Self> {
        self.0.parent().map(|parent| Self(parent.to_path_buf()))
    }

    pub fn file_name(&self) -> Option<&std::ffi::OsStr> {
        self.0.file_name()
    }

    pub fn as_path(&self) -> &Path {
        &self.0
    }

    /// The same name with `suffix` appended to its last name.
    #[must_use]
    pub fn with_suffix(&self, suffix: &str) -> Self {
        let mut name = self.0.as_os_str().to_owned();
        name.push(suffix);
        Self(PathBuf::from(name))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FileKind {
    File,
    Dir,
    Symlink,
    Other,
}

/// What a look at a name tells (without following a symlink).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stat {
    pub kind: FileKind,
    pub mode: u32,
    pub len: u64,
}

/// A file made by `create`, `create_unique`: the open handle other programs cannot take away.
pub trait Writer: Send {
    fn write_all(&mut self, bytes: &[u8]) -> DiskResult<()>;
    fn set_mode(&mut self, mode: u32) -> DiskResult<()>;
}

/// What the file a [`Disk::replace_file_keeping`] swapped into place holds under the staged name.
#[derive(PartialEq, Eq)]
enum Staged {
    /// The new bytes: nothing was exchanged.
    New,
    /// The bytes the file had.
    Displaced,
    /// Nothing: the staged file was moved to a name that had no file.
    Gone,
}

fn sidecar_of(staged: &Rel) -> Rel {
    staged.with_suffix(".base")
}

/// The disk under the base directory: primitives, and the algorithms made of them. Paths the
/// daemon names are absolute, below [`Disk::base`]; they pass [`Disk::relative`] once.
pub trait Disk: Send + Sync {
    /// The base directory, as the daemon names it.
    fn base(&self) -> &Path;
    /// The base directory without symlinks, if the disk can tell.
    fn canonical_base(&self) -> PathBuf;
    /// Checks that `absolute` is below the base directory (also through symlinks that stay inside
    /// it) and tells the path below it.
    fn relative(&self, absolute: &Path) -> Result<Rel>;

    /// Looks: read a whole file.
    fn read(&self, path: &Rel) -> DiskResult<Vec<u8>>;
    /// Looks at a name without following a symlink. `None`: nothing there that can be looked at,
    /// like `Path::exists`, which takes every failure for a missing file.
    fn stat(&self, path: &Rel) -> DiskResult<Option<Stat>>;
    /// The names in a directory, sorted.
    fn list(&self, dir: &Rel) -> DiskResult<Vec<OsString>>;

    /// Changes. Makes the directory unless a directory is there; the parent must exist.
    fn mkdir(&self, path: &Rel) -> DiskResult<()>;
    /// Opens a file for writing from its start, creating it or emptying it.
    fn create(&self, path: &Rel) -> DiskResult<Box<dyn Writer>>;
    /// Creates a new file in `dir` with a name that starts with `prefix`.
    fn create_unique(&self, dir: &Rel, prefix: &str) -> DiskResult<(Rel, Box<dyn Writer>)>;
    /// Writes at the end of a file that exists.
    fn append(&self, path: &Rel, bytes: &[u8]) -> DiskResult<()>;
    /// Moves a name onto another, replacing what is there.
    fn rename(&self, from: &Rel, to: &Rel) -> DiskResult<()>;
    /// Moves a name onto another that must not exist (where the system can tell).
    fn rename_noreplace(&self, from: &Rel, to: &Rel) -> DiskResult<()>;
    /// Swaps what two names point to; both must exist.
    fn exchange(&self, a: &Rel, b: &Rel) -> DiskResult<()>;
    fn unlink(&self, path: &Rel) -> DiskResult<()>;

    /// The files to share, by the rules of the ignore files.
    fn enumerate_non_ignored_files(&self, app_config: &AppConfig) -> Vec<PathBuf>;
    /// Whether a file is not one of the files to share.
    fn ignored(&self, app_config: &AppConfig, absolute: &Path) -> Result<bool>;

    /// The absolute path of a path below the base directory.
    fn absolute(&self, path: &Rel) -> PathBuf {
        self.base().join(path.as_path())
    }

    fn read_file(&self, absolute: &Path) -> Result<Vec<u8>> {
        Ok(self.read(&self.relative(absolute)?)?)
    }

    fn exists(&self, absolute: &Path) -> Result<bool> {
        let path = self.relative(absolute)?;
        Ok(self
            .stat(&path)?
            .is_some_and(|stat| stat.kind != FileKind::Symlink))
    }

    /// Makes the directory and the ones above it.
    fn make_dirs(&self, dir: &Rel) -> DiskResult<()> {
        let mut path = Rel::root();
        for component in dir.as_path().components() {
            path = path.join(component.as_os_str())?;
            if !self
                .stat(&path)?
                .is_some_and(|stat| stat.kind == FileKind::Dir)
            {
                self.mkdir(&path)?;
            }
        }
        Ok(())
    }

    fn create_dir_all(&self, absolute: &Path) -> Result<()> {
        Ok(self.make_dirs(&self.relative(absolute)?)?)
    }

    /// Writes content to a file, creating the parent directories, if they don't exist.
    fn write_file(&self, absolute: &Path, content: &[u8]) -> Result<()> {
        let path = self.relative(absolute)?;
        self.make_dirs(&path.parent().context("File has no parent")?)?;
        // The final name is not followed even if it is a symlink: a dangling one could point
        // outside the base directory.
        self.create(&path)?.write_all(content)?;
        Ok(())
    }

    /// Atomically replaces a file and returns the bytes it replaced.
    /// Keeping the displaced file prevents a concurrent Git checkout from disappearing between
    /// the daemon's last read and its write. Existing permissions are preserved.
    fn replace_file(&self, absolute: &Path, content: &[u8]) -> Result<Option<Vec<u8>>> {
        self.replace_file_keeping(absolute, content, None, None)
            .map(|(displaced, _)| displaced)
    }

    /// Like `replace_file`. With a `keep_prefix`, the displaced file also stays in `.teamtypev`
    /// under a name starting with it, and its path is returned: a kill before the caller has
    /// saved the displaced bytes elsewhere then cannot lose them. `base` (the content the caller
    /// last read) is stored next to it as `<name>.base` before the swap. The caller removes both
    /// afterwards (`remove_displaced`).
    fn replace_file_keeping(
        &self,
        absolute: &Path,
        content: &[u8],
        keep_prefix: Option<&str>,
        base: Option<&[u8]>,
    ) -> Result<(Option<Vec<u8>>, Option<PathBuf>)> {
        let path = self.relative(absolute)?;
        self.make_dirs(&path.parent().context("File has no parent")?)?;
        let metadata = Rel::metadata();
        self.make_dirs(&metadata)?;
        // Kept until removed below: a process that dies half-way leaves what it had staged.
        let (mut staged, file) = self.create_unique(&metadata, ".tmp")?;
        let mut holds = Staged::New;
        let result = swap_in(
            self,
            &path,
            content,
            file,
            &mut staged,
            keep_prefix.map(|prefix| (prefix, base)),
            &mut holds,
        );
        // Displaced bytes the caller asked to keep stay also when they could not be read back:
        // they may be the only copy of what another program wrote.
        let keep = keep_prefix.is_some() && holds == Staged::Displaced;
        if !keep {
            let _ = self.unlink(&staged);
            let _ = self.unlink(&sidecar_of(&staged));
        }
        Ok((result?, keep.then(|| self.absolute(&staged))))
    }

    /// Removes a displaced file kept by `replace_file_keeping` and its stored base.
    fn remove_displaced(&self, kept: &Path) {
        if let Ok(kept) = self.relative(kept) {
            let _ = self.unlink(&kept);
            let _ = self.unlink(&sidecar_of(&kept));
        }
    }

    /// The entries of a directory, sorted by name; none if it cannot be read.
    fn list_dir(&self, absolute_dir: &Path) -> Vec<PathBuf> {
        let Ok(dir) = self.relative(absolute_dir) else {
            return vec![];
        };
        self.list(&dir)
            .unwrap_or_default()
            .into_iter()
            .map(|name| absolute_dir.join(name))
            .collect()
    }

    fn append_file(&self, absolute: &Path, content: &[u8]) -> Result<()> {
        let path = self.relative(absolute)?;
        // A process that dies while appending can leave part of the bytes.
        #[cfg(test)]
        {
            let (head, tail) = content.split_at(content.len() / 2);
            self.append(&path, head)?;
            self.append(&path, tail)?;
        }
        #[cfg(not(test))]
        self.append(&path, content)?;
        Ok(())
    }

    fn rename_file(&self, old: &Path, new: &Path) -> Result<()> {
        Ok(self.rename(&self.relative(old)?, &self.relative(new)?)?)
    }

    fn remove_file(&self, absolute: &Path) -> Result<()> {
        Ok(self.unlink(&self.relative(absolute)?)?)
    }

    /// Removes a file and returns the bytes that were removed. The file is first renamed into
    /// `.teamtypev`, so bytes an outside process writes to that name later make a new file, and
    /// the bytes returned are exactly those that were removed (unlike read-then-unlink, which
    /// loses a write landing between the two). With a `keep_prefix`, the file stays there under a
    /// name starting with it, and its path is returned: the caller removes it
    /// (`remove_displaced`) or puts it back (`restore_taken`), and a process that dies before that
    /// leaves the bytes where the next one finds them.
    fn remove_file_returning(
        &self,
        absolute: &Path,
        keep_prefix: Option<&str>,
    ) -> Result<(Vec<u8>, Option<PathBuf>)> {
        let path = self.relative(absolute)?;
        let metadata = Rel::metadata();
        self.make_dirs(&metadata)?;
        // Kept until removed below: a process that dies half-way leaves what it had taken. The
        // move replaces the reserved empty file.
        let (taken, _reserved) =
            self.create_unique(&metadata, keep_prefix.unwrap_or(".removed"))?;
        if let Err(error) = self.rename(&path, &taken) {
            let _ = self.unlink(&taken);
            return Err(error.into());
        }
        match self.read(&taken) {
            Ok(bytes) if keep_prefix.is_some() => Ok((bytes, Some(self.absolute(&taken)))),
            Ok(bytes) => {
                // A leftover is clutter; the caller must still get the bytes.
                let _ = self.unlink(&taken);
                Ok((bytes, None))
            }
            Err(error) => {
                // Not a regular file we can read: put it back.
                let _ = self.rename_noreplace(&taken, &path);
                Err(error.into())
            }
        }
    }

    /// Puts a file taken with `remove_file_returning` back at its name; fails if a file is there
    /// by now (where the system can tell: that one is another program's and stays).
    fn restore_taken(&self, taken: &Path, absolute: &Path) -> Result<()> {
        let path = self.relative(absolute)?;
        self.make_dirs(&path.parent().context("File has no parent")?)?;
        Ok(self.rename_noreplace(&self.relative(taken)?, &path)?)
    }
}

/// Fills the staged file and exchanges it with the file at `path`; the bytes that were there.
///
/// With `keep` (the prefix of the name the displaced file keeps, and the base to store next to
/// it), the staged file gets that name once it holds all its bytes: a process that dies between
/// creating and filling it leaves a neutral `.tmp` file, not an empty file that a restart takes
/// for the displaced text of a user.
fn swap_in<D: Disk + ?Sized>(
    disk: &D,
    path: &Rel,
    content: &[u8],
    mut file: Box<dyn Writer>,
    staged: &mut Rel,
    keep: Option<(&str, Option<&[u8]>)>,
    holds: &mut Staged,
) -> DiskResult<Option<Vec<u8>>> {
    file.write_all(content)?;
    if let Some((prefix, base)) = keep {
        let unique = staged
            .file_name()
            .and_then(std::ffi::OsStr::to_str)
            .and_then(|name| name.strip_prefix(".tmp"))
            .ok_or_else(|| DiskError::other("A staged file with an unexpected name"))?;
        let named = staged
            .parent()
            .unwrap_or_else(Rel::root)
            .join(format!("{prefix}{unique}"))?;
        disk.rename_noreplace(staged, &named)?;
        *staged = named;
        if let Some(base) = base {
            disk.create(&sidecar_of(staged))?.write_all(base)?;
        }
    }
    let staged = &*staged;
    if let Some(stat) = disk.stat(path)? {
        file.set_mode(stat.mode & 0o7777)?;
    }
    loop {
        match disk.exchange(path, staged) {
            Ok(()) => {
                *holds = Staged::Displaced;
                return disk.read(staged).map(Some);
            }
            Err(error) if error.kind == Kind::NotFound => {
                match disk.rename_noreplace(staged, path) {
                    Ok(()) => {
                        *holds = Staged::Gone;
                        return Ok(None);
                    }
                    Err(error) if error.kind == Kind::Exists => {}
                    Err(error) => return Err(error),
                }
            }
            Err(error) => return Err(error),
        }
    }
}

/// The disk of the machine below `base`: `openat` chains that follow no symlink, `renameat2`.
pub struct RealDisk {
    base: PathBuf,
}

impl RealDisk {
    pub fn new(base: &Path) -> Self {
        Self {
            base: base.to_path_buf(),
        }
    }

    fn open_base(&self) -> DiskResult<OwnedFd> {
        Ok(rustix::fs::openat(
            CWD,
            &self.base,
            OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC,
            Mode::empty(),
        )?)
    }

    /// Opens a directory below the base directory one name at a time without following symlinks,
    /// so a concurrent swap of a directory for a symlink cannot redirect the operation outside
    /// the base directory.
    fn open_dir(&self, dir: &Rel) -> DiskResult<OwnedFd> {
        let mut fd = self.open_base()?;
        for component in dir.as_path().components() {
            fd = open_dir_nofollow(&fd, component.as_os_str())?;
        }
        Ok(fd)
    }

    /// The directory of a path, opened, and its last name.
    fn open_parent(&self, path: &Rel) -> DiskResult<(OwnedFd, OsString)> {
        let name = path
            .file_name()
            .ok_or_else(|| DiskError::other("Path has no file name inside the base directory"))?
            .to_owned();
        let parent = path.parent().unwrap_or_else(Rel::root);
        Ok((self.open_dir(&parent)?, name))
    }

    /// Opens a path below the base directory; no name, including the last, is a followed symlink.
    fn open_file(&self, path: &Rel, flags: OFlags, mode: u32) -> DiskResult<File> {
        let (dir, name) = self.open_parent(path)?;
        let fd = rustix::fs::openat(
            &dir,
            &name,
            flags | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_raw_mode(mode),
        )?;
        Ok(File::from(fd))
    }
}

fn open_dir_nofollow(dir: &OwnedFd, name: &std::ffi::OsStr) -> DiskResult<OwnedFd> {
    Ok(rustix::fs::openat(
        dir,
        name,
        OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::RDONLY | OFlags::CLOEXEC,
        Mode::empty(),
    )?)
}

struct RealWriter(File);

impl Writer for RealWriter {
    fn write_all(&mut self, bytes: &[u8]) -> DiskResult<()> {
        Ok(Write::write_all(&mut self.0, bytes)?)
    }

    fn set_mode(&mut self, mode: u32) -> DiskResult<()> {
        Ok(self.0.set_permissions(fs::Permissions::from_mode(mode))?)
    }
}

impl Disk for RealDisk {
    fn base(&self) -> &Path {
        &self.base
    }

    fn canonical_base(&self) -> PathBuf {
        fs::canonicalize(&self.base).unwrap_or_else(|_| self.base.clone())
    }

    fn relative(&self, absolute: &Path) -> Result<Rel> {
        let (canonical_base, canonical) = canonical_inside(&self.base, absolute)?;
        Ok(Rel::new(canonical.strip_prefix(&canonical_base)?)?)
    }

    fn read(&self, path: &Rel) -> DiskResult<Vec<u8>> {
        let mut file = self.open_file(path, OFlags::RDONLY, 0)?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        Ok(bytes)
    }

    fn stat(&self, path: &Rel) -> DiskResult<Option<Stat>> {
        let Ok((dir, name)) = self.open_parent(path) else {
            return Ok(None);
        };
        let Ok(stat) = rustix::fs::statat(&dir, &name, AtFlags::SYMLINK_NOFOLLOW) else {
            return Ok(None);
        };
        let kind = match rustix::fs::FileType::from_raw_mode(stat.st_mode) {
            rustix::fs::FileType::RegularFile => FileKind::File,
            rustix::fs::FileType::Directory => FileKind::Dir,
            rustix::fs::FileType::Symlink => FileKind::Symlink,
            _ => FileKind::Other,
        };
        // `st_mode` is `u16` on macOS and `u32` elsewhere.
        #[cfg(target_vendor = "apple")]
        let mode = u32::from(stat.st_mode);
        #[cfg(not(target_vendor = "apple"))]
        let mode = stat.st_mode;
        Ok(Some(Stat {
            kind,
            mode,
            len: stat.st_size.try_into().unwrap_or(0),
        }))
    }

    fn list(&self, dir: &Rel) -> DiskResult<Vec<OsString>> {
        use std::os::unix::ffi::OsStrExt;
        let fd = self.open_dir(dir)?;
        let mut names = vec![];
        for entry in rustix::fs::Dir::read_from(&fd)? {
            let entry = entry?;
            let name = std::ffi::OsStr::from_bytes(entry.file_name().to_bytes());
            if name != "." && name != ".." {
                names.push(name.to_owned());
            }
        }
        names.sort();
        Ok(names)
    }

    fn mkdir(&self, path: &Rel) -> DiskResult<()> {
        let (dir, name) = self.open_parent(path)?;
        match rustix::fs::mkdirat(&dir, &name, Mode::from_raw_mode(0o777)) {
            Ok(()) => Ok(()),
            // Fine if what is there is a directory.
            Err(rustix::io::Errno::EXIST) => open_dir_nofollow(&dir, &name).map(drop),
            Err(error) => Err(error.into()),
        }
    }

    fn create(&self, path: &Rel) -> DiskResult<Box<dyn Writer>> {
        let file = self.open_file(path, OFlags::WRONLY | OFlags::CREATE | OFlags::TRUNC, 0o666)?;
        Ok(Box::new(RealWriter(file)))
    }

    fn create_unique(&self, dir: &Rel, prefix: &str) -> DiskResult<(Rel, Box<dyn Writer>)> {
        let fd = self.open_dir(dir)?;
        for _ in 0..100 {
            let name = format!("{prefix}{:06x}", rand::rng().random::<u32>() & 0x00FF_FFFF);
            match rustix::fs::openat(
                &fd,
                &name,
                OFlags::RDWR | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::from_raw_mode(0o600),
            ) {
                Ok(file) => {
                    return Ok((dir.join(&name)?, Box::new(RealWriter(File::from(file)))));
                }
                Err(rustix::io::Errno::EXIST) => {}
                Err(error) => return Err(error.into()),
            }
        }
        Err(DiskError::new(
            Kind::Exists,
            "no unused name in the directory",
        ))
    }

    fn append(&self, path: &Rel, bytes: &[u8]) -> DiskResult<()> {
        let mut file = self.open_file(path, OFlags::WRONLY | OFlags::APPEND, 0)?;
        Ok(file.write_all(bytes)?)
    }

    fn rename(&self, from: &Rel, to: &Rel) -> DiskResult<()> {
        let (from_dir, from_name) = self.open_parent(from)?;
        let (to_dir, to_name) = self.open_parent(to)?;
        Ok(rustix::fs::renameat(
            &from_dir, &from_name, &to_dir, &to_name,
        )?)
    }

    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    ))]
    fn rename_noreplace(&self, from: &Rel, to: &Rel) -> DiskResult<()> {
        let (from_dir, from_name) = self.open_parent(from)?;
        let (to_dir, to_name) = self.open_parent(to)?;
        Ok(rustix::fs::renameat_with(
            &from_dir,
            &from_name,
            &to_dir,
            &to_name,
            rustix::fs::RenameFlags::NOREPLACE,
        )?)
    }

    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    )))]
    fn rename_noreplace(&self, from: &Rel, to: &Rel) -> DiskResult<()> {
        self.rename(from, to)
    }

    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    ))]
    fn exchange(&self, a: &Rel, b: &Rel) -> DiskResult<()> {
        let (a_dir, a_name) = self.open_parent(a)?;
        let (b_dir, b_name) = self.open_parent(b)?;
        Ok(rustix::fs::renameat_with(
            &a_dir,
            &a_name,
            &b_dir,
            &b_name,
            rustix::fs::RenameFlags::EXCHANGE,
        )?)
    }

    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    )))]
    fn exchange(&self, a: &Rel, b: &Rel) -> DiskResult<()> {
        let _ = (a, b);
        Err(DiskError::other(
            "Atomic file exchange is unsupported on this platform",
        ))
    }

    fn unlink(&self, path: &Rel) -> DiskResult<()> {
        let (dir, name) = self.open_parent(path)?;
        Ok(rustix::fs::unlinkat(&dir, &name, AtFlags::empty())?)
    }

    fn enumerate_non_ignored_files(&self, app_config: &AppConfig) -> Vec<PathBuf> {
        enumerate_non_ignored_files(app_config)
    }

    fn ignored(&self, app_config: &AppConfig, absolute: &Path) -> Result<bool> {
        ignored(app_config, absolute)
    }
}

/// Test fault injection. At a chosen point (see `Point`) of the disk access under a directory,
/// an armed fault makes the access fail, or kills the process there (every later change fails
/// too), or lets another program change the disk right then.
#[cfg(test)]
pub mod fault {
    use super::{DiskError, DiskResult, Kind, Point};
    use std::cell::RefCell;
    use std::path::{Path, PathBuf};

    pub enum Action {
        /// Never at a look: a failure due there happens at the next change.
        Fail,
        /// Only at a look: a failure due at a change happens at the next look.
        FailLook,
        /// Never at a look: dying there is dying at the next change.
        Crash,
        /// What another program does to the disk at that point.
        Outside(Box<dyn FnOnce()>),
    }

    struct Armed {
        dir: PathBuf,
        remaining: usize,
        /// `None` once an outside action ran.
        action: Option<Action>,
        /// Count every point, not only the ones before a change.
        every_point: bool,
        fired: bool,
    }

    thread_local! {
        static ARMED: RefCell<Option<Armed>> = const { RefCell::new(None) };
    }

    fn arm_with(dir: &Path, after: usize, action: Action, every_point: bool) {
        ARMED.with(|armed| {
            *armed.borrow_mut() = Some(Armed {
                dir: dir.to_path_buf(),
                remaining: after,
                action: Some(action),
                every_point,
                fired: false,
            });
        });
    }

    /// The fault goes off at the change of the disk after `after` changes.
    pub fn arm(dir: &Path, after: usize, crash: bool) {
        let action = if crash { Action::Crash } else { Action::Fail };
        arm_with(dir, after, action, false);
    }

    /// The fault goes off at the point after `after` points of any kind.
    pub fn arm_at_any_point(dir: &Path, after: usize, action: Action) {
        arm_with(dir, after, action, true);
    }

    /// Stops injecting; whether a fault was injected.
    pub fn disarm() -> bool {
        ARMED.with(|armed| armed.borrow_mut().take().is_some_and(|armed| armed.fired))
    }

    /// Whether the armed fault went off already.
    pub fn fired() -> bool {
        ARMED.with(|armed| armed.borrow().as_ref().is_some_and(|armed| armed.fired))
    }

    pub fn check(base_dir: &Path, point: Point) -> DiskResult<()> {
        let outside = ARMED.with(|armed| {
            let mut armed = armed.borrow_mut();
            let Some(armed) = armed.as_mut().filter(|armed| armed.dir == base_dir) else {
                return Ok(None);
            };
            let crash = matches!(armed.action, Some(Action::Crash));
            if armed.fired {
                if crash && point != Point::Look {
                    return Err(DiskError::new(
                        Kind::Injected,
                        "injected crash: the process is gone",
                    ));
                }
                return Ok(None);
            }
            if point == Point::Look && (!armed.every_point || crash) {
                return Ok(None);
            }
            if armed.remaining > 0 {
                armed.remaining -= 1;
                return Ok(None);
            }
            let waits = match armed.action {
                // Looks do not fail: the failure waits for the next change.
                Some(Action::Fail) => point == Point::Look,
                Some(Action::FailLook) => point == Point::Change,
                _ => false,
            };
            if waits {
                return Ok(None);
            }
            armed.fired = true;
            if std::env::var_os("RACE_DEBUG").is_some() {
                let trace = std::backtrace::Backtrace::force_capture().to_string();
                let frames: Vec<&str> = trace
                    .lines()
                    .map(str::trim)
                    .filter(|line| line.starts_with("at ./src/") && !line.contains("sandbox.rs"))
                    .take(6)
                    .collect();
                eprintln!("FAULT at a {point:?} point: {}", frames.join(" < "));
            }
            match armed.action.take() {
                Some(Action::Outside(outside)) => Ok(Some(outside)),
                action => {
                    armed.action = action;
                    Err(DiskError::new(Kind::Injected, "injected I/O fault"))
                }
            }
        })?;
        // Run with the fault state released: the other program is not the daemon.
        if let Some(outside) = outside {
            outside();
        }
        Ok(())
    }
}

/// A disk that passes a point of [`fault`] before every primitive. Every primitive is a point by
/// construction: nothing else in the algorithms has to place one.
#[cfg(test)]
pub struct Faulted<D>(pub D);

#[cfg(test)]
impl<D: Disk> Faulted<D> {
    fn at(&self, point: Point) -> DiskResult<()> {
        fault::check(self.0.base(), point)
    }
}

#[cfg(test)]
struct FaultedWriter {
    inner: Box<dyn Writer>,
    base: PathBuf,
}

#[cfg(test)]
impl Writer for FaultedWriter {
    fn write_all(&mut self, bytes: &[u8]) -> DiskResult<()> {
        fault::check(&self.base, Point::Change)?;
        self.inner.write_all(bytes)
    }

    fn set_mode(&mut self, mode: u32) -> DiskResult<()> {
        fault::check(&self.base, Point::Change)?;
        self.inner.set_mode(mode)
    }
}

#[cfg(test)]
impl<D: Disk> Disk for Faulted<D> {
    fn base(&self) -> &Path {
        self.0.base()
    }

    fn canonical_base(&self) -> PathBuf {
        self.0.canonical_base()
    }

    fn relative(&self, absolute: &Path) -> Result<Rel> {
        self.0.relative(absolute)
    }

    fn read(&self, path: &Rel) -> DiskResult<Vec<u8>> {
        self.at(Point::Look)?;
        self.0.read(path)
    }

    fn stat(&self, path: &Rel) -> DiskResult<Option<Stat>> {
        self.at(Point::Look)?;
        self.0.stat(path)
    }

    fn list(&self, dir: &Rel) -> DiskResult<Vec<OsString>> {
        self.at(Point::Look)?;
        self.0.list(dir)
    }

    fn mkdir(&self, path: &Rel) -> DiskResult<()> {
        self.at(Point::Change)?;
        self.0.mkdir(path)
    }

    fn create(&self, path: &Rel) -> DiskResult<Box<dyn Writer>> {
        self.at(Point::Change)?;
        Ok(Box::new(FaultedWriter {
            inner: self.0.create(path)?,
            base: self.0.base().to_path_buf(),
        }))
    }

    fn create_unique(&self, dir: &Rel, prefix: &str) -> DiskResult<(Rel, Box<dyn Writer>)> {
        self.at(Point::Change)?;
        let (path, inner) = self.0.create_unique(dir, prefix)?;
        let base = self.0.base().to_path_buf();
        Ok((path, Box::new(FaultedWriter { inner, base })))
    }

    fn append(&self, path: &Rel, bytes: &[u8]) -> DiskResult<()> {
        self.at(Point::Change)?;
        self.0.append(path, bytes)
    }

    fn rename(&self, from: &Rel, to: &Rel) -> DiskResult<()> {
        self.at(Point::Change)?;
        self.0.rename(from, to)
    }

    fn rename_noreplace(&self, from: &Rel, to: &Rel) -> DiskResult<()> {
        self.at(Point::Change)?;
        self.0.rename_noreplace(from, to)
    }

    fn exchange(&self, a: &Rel, b: &Rel) -> DiskResult<()> {
        self.at(Point::Change)?;
        self.0.exchange(a, b)
    }

    fn unlink(&self, path: &Rel) -> DiskResult<()> {
        self.at(Point::Change)?;
        self.0.unlink(path)
    }

    fn enumerate_non_ignored_files(&self, app_config: &AppConfig) -> Vec<PathBuf> {
        self.0.enumerate_non_ignored_files(app_config)
    }

    fn ignored(&self, app_config: &AppConfig, absolute: &Path) -> Result<bool> {
        self.0.ignored(app_config, absolute)
    }
}

/// The disk of the machine below `base_dir`. In tests it passes the points of [`fault`].
pub fn real(base_dir: &Path) -> Box<dyn Disk> {
    #[cfg(test)]
    {
        Box::new(Faulted(RealDisk::new(base_dir)))
    }
    #[cfg(not(test))]
    {
        Box::new(RealDisk::new(base_dir))
    }
}

pub fn read_file(absolute_base_dir: &Path, absolute_file_path: &Path) -> Result<Vec<u8>> {
    real(absolute_base_dir).read_file(absolute_file_path)
}

/// Writes content to a file, creating the parent directories, if they don't exist.
pub fn write_file(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
) -> Result<()> {
    real(absolute_base_dir).write_file(absolute_file_path, content)
}

#[cfg(test)]
pub fn replace_file(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
) -> Result<Option<Vec<u8>>> {
    real(absolute_base_dir).replace_file(absolute_file_path, content)
}

#[cfg(test)]
pub fn replace_file_keeping(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
    keep_prefix: Option<&str>,
    base: Option<&[u8]>,
) -> Result<(Option<Vec<u8>>, Option<PathBuf>)> {
    real(absolute_base_dir).replace_file_keeping(absolute_file_path, content, keep_prefix, base)
}

pub fn append_file(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
) -> Result<()> {
    real(absolute_base_dir).append_file(absolute_file_path, content)
}

pub fn rename_file(
    absolute_base_dir: &Path,
    absolute_file_path_old: &Path,
    absolute_file_path_new: &Path,
) -> Result<()> {
    real(absolute_base_dir).rename_file(absolute_file_path_old, absolute_file_path_new)
}

pub fn remove_file(absolute_base_dir: &Path, absolute_file_path: &Path) -> Result<()> {
    real(absolute_base_dir).remove_file(absolute_file_path)
}

#[cfg(test)]
pub fn remove_file_returning(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    keep_prefix: Option<&str>,
) -> Result<(Vec<u8>, Option<PathBuf>)> {
    real(absolute_base_dir).remove_file_returning(absolute_file_path, keep_prefix)
}

pub fn create_dir(absolute_base_dir: &Path, absolute_dir_path: &Path) -> Result<()> {
    let canonical_dir_path =
        check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_dir_path)?;
    let has_dir = canonical_dir_path.exists() && canonical_dir_path.is_dir();
    if !has_dir {
        fs::create_dir(&canonical_dir_path)?;
        let permissions = fs::Permissions::from_mode(0o700);
        fs::set_permissions(canonical_dir_path, permissions)?;
    }
    Ok(())
}

pub fn exists(absolute_base_dir: &Path, absolute_file_path: &Path) -> Result<bool> {
    real(absolute_base_dir).exists(absolute_file_path)
}

pub fn enumerate_non_ignored_files(app_config: &AppConfig) -> Vec<PathBuf> {
    let walk = WalkBuilder::new(&app_config.base_dir)
        .add_custom_ignore_filename(".teamtypevignore")
        .standard_filters(true)
        .hidden(false)
        .require_git(false)
        // Interestingly, the standard filters don't seem to ignore .git.
        .filter_entry(move |dir_entry| {
            // File names need not be UTF-8: such a file is skipped later, not a reason to crash.
            let name = dir_entry.file_name();
            !crate::git_forward::EXCLUDED_NAMES
                .iter()
                .any(|excluded| name == *excluded)
                && !name.as_encoded_bytes().ends_with(b"~")
        })
        .build();

    let mut files: Vec<PathBuf> = walk
        .filter_map(Result::ok)
        .filter(|dir_entry| {
            !dir_entry
                .file_type()
                .expect("Couldn't get file type of dir entry")
                .is_dir()
        })
        .map(|dir_entry| dir_entry.path().to_path_buf())
        .collect();

    // 🧑 "fix the ignore issue": a file that Git tracks must reach the peers, or their Git
    // sees it as deleted.
    let known: std::collections::HashSet<PathBuf> = files.iter().cloned().collect();
    let config_dir = app_config.base_dir.join(".teamtypev");
    files.extend(
        (if app_config.is_host() {
            crate::config::git_tracked_files(&app_config.base_dir)
        } else {
            vec![]
        })
        .into_iter()
        .filter(|path| {
            !known.contains(path)
                && !path.starts_with(&config_dir)
                && !crate::git_forward::excluded(
                    path.strip_prefix(&app_config.base_dir).unwrap_or(path),
                )
        }),
    );

    files
}

// TODO: Don't build the list of ignored files on every call.
// TODO: Allow calling this for non-existing files.
pub fn ignored(app_config: &AppConfig, absolute_file_path: &Path) -> Result<bool> {
    let canonical_file_path =
        check_inside_base_dir_and_canonicalize(&app_config.base_dir, absolute_file_path)?;

    Ok(!enumerate_non_ignored_files(app_config)
        .into_iter()
        .map(|path_buf| absolute_and_canonicalized(&path_buf))
        .collect::<Result<Vec<_>>>()?
        .contains(&canonical_file_path))
}

/// Whether a sandbox call failed because the file, or a directory on the way to it, is missing.
///
/// The sandbox opens files with system calls whose error is a [`DiskError`] or a
/// [`rustix::io::Errno`], which do not downcast to [`std::io::Error`]: ask here instead of
/// comparing error kinds at the caller.
#[must_use]
pub fn is_not_found(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| {
        cause
            .downcast_ref::<DiskError>()
            .is_some_and(|disk| disk.kind == Kind::NotFound)
            || cause
                .downcast_ref::<rustix::io::Errno>()
                .is_some_and(|errno| *errno == rustix::io::Errno::NOENT)
            || cause
                .downcast_ref::<std::io::Error>()
                .is_some_and(|io| io.kind() == std::io::ErrorKind::NotFound)
    })
}

/// The canonical base directory and the canonical path, if the path is inside the base directory.
fn canonical_inside(base_dir: &Path, path: &Path) -> Result<(PathBuf, PathBuf)> {
    let canonical_base_dir = absolute_and_canonicalized(base_dir)?;
    let canonical_path = absolute_and_canonicalized(path)?;

    if !canonical_path.starts_with(&canonical_base_dir) {
        let canonical_path_str = &canonical_path.display();
        let canonical_base_dir_str = &canonical_base_dir.display();
        bail!(
            "File path {canonical_path_str} is not inside the base directory {canonical_base_dir_str}"
        );
    }

    Ok((canonical_base_dir, canonical_path))
}

fn check_inside_base_dir_and_canonicalize(base_dir: &Path, path: &Path) -> Result<PathBuf> {
    canonical_inside(base_dir, path).map(|(_, canonical_path)| canonical_path)
}

pub(crate) fn absolute_and_canonicalized(path: &Path) -> Result<PathBuf> {
    if !path.is_absolute() {
        bail!("Path is not absolute.");
    }

    // Remove any ".." and "." from the path.
    let canonical_path = path.clean();
    let mut suffix_path = PathBuf::new();
    let mut prefix_path = canonical_path;

    for component in path.components().rev() {
        if prefix_path.exists() {
            break;
        }
        prefix_path.pop();
        if let Component::Normal(os_str) = component {
            suffix_path = if suffix_path.components().count() != 0 {
                Path::new(os_str).join(&suffix_path)
            } else {
                Path::new(os_str).to_path_buf()
            };
        } else {
            bail!("Got unexpected Component variant while canonicalizing");
        }
    }

    let mut canonical_path = prefix_path
        .canonicalize()
        .context("Failed to canonicalize path, probably the file disappeared already")?;

    if suffix_path.components().count() != 0 {
        canonical_path = canonical_path.join(suffix_path);
    }

    Ok(canonical_path)
}

#[cfg(test)]
mod tests {
    /// A missing file, and a file in a missing directory, are told apart from other failures,
    /// whatever the type of the error the system call gave.
    #[test]
    fn a_missing_file_is_recognized() -> Result<()> {
        let dir = tempdir()?;
        fs::create_dir(dir.path().join("sub"))?;
        for missing in ["file", "sub/file", "nowhere/file"] {
            let error = read_file(dir.path(), &dir.path().join(missing)).expect_err("missing");
            assert!(is_not_found(&error), "{missing}: {error:#}");
        }
        let error = read_file(dir.path(), &dir.path().join("sub")).expect_err("a directory");
        assert!(!is_not_found(&error), "{error:#}");
        Ok(())
    }

    /// Produces an ordinary replacement failure without permissions or mount setup.
    #[test]
    fn replacement_failure_preserves_original_bytes() -> Result<()> {
        let dir = tempdir()?;
        fs::write(dir.path().join(".teamtypev"), b"occupied")?;
        let path = dir.path().join("file.txt");
        fs::write(&path, b"original")?;
        assert!(replace_file(dir.path(), &path, b"shared").is_err());
        assert_eq!(fs::read(path)?, b"original");
        Ok(())
    }

    #[test]
    fn joiner_does_not_enumerate_stale_tracked_ignored_files() -> Result<()> {
        let root = tempdir()?;
        let repo = git2::Repository::init(root.path())?;
        fs::write(root.path().join(".gitignore"), "stale\n")?;
        fs::write(root.path().join("stale"), "old index entry")?;
        let mut index = repo.index()?;
        index.add_path(Path::new("stale"))?;
        index.write()?;
        let mut config = AppConfig {
            base_dir: root.path().to_path_buf(),
            ..Default::default()
        };
        assert!(enumerate_non_ignored_files(&config).contains(&root.path().join("stale")));
        config.peer = Some(crate::config::Peer::SecretAddress(String::new()));
        assert!(!enumerate_non_ignored_files(&config).contains(&root.path().join("stale")));
        Ok(())
    }
    use std::os::unix::fs::symlink;

    use tempfile::{TempDir, tempdir};

    use super::*;

    fn temp_dir_setup() -> TempDir {
        let dir = tempdir().expect("Failed to create temp directory");
        let project_dir = dir.path().join("project");
        fs::create_dir(&project_dir).expect("Failed to create directory");
        fs::write(project_dir.join("a"), b"This is a file").expect("Failed to write file");
        fs::create_dir(project_dir.join("dir")).expect("Failed to create directory");
        fs::write(project_dir.join("dir").join("b"), b"This is b file")
            .expect("Failed to write file");
        fs::write(
            dir.path().join("file-outside-of-project"),
            b"This is a file outside of project",
        )
        .expect("Failed to write file");

        dir
    }

    #[test]
    fn does_canonicalize_symlink_dir() {
        let dir = temp_dir_setup();
        let linked_project = dir.path().join("ln_project");
        let project = dir.path().join("project");
        symlink(&project, &linked_project).unwrap();
        assert_eq!(
            absolute_and_canonicalized(&linked_project).unwrap(),
            project.canonicalize().unwrap()
        );
    }

    #[test]
    fn does_canonicalize_symlink_file() {
        let dir = temp_dir_setup();
        let linked_project = dir.path().join("ln_project");
        let project = dir.path().join("project");
        symlink(&project, &linked_project).unwrap();

        let ln_file = linked_project.join("c");

        assert_eq!(
            absolute_and_canonicalized(&ln_file).unwrap().to_str(),
            project.canonicalize().unwrap().join("c").to_str()
        );
    }

    #[test]
    fn does_canonicalize_symlink_notexisting_file() {
        let dir = temp_dir_setup();
        let linked_project = dir.path().join("ln_project");
        let project = dir.path().join("project");
        symlink(&project, &linked_project).unwrap();

        let file = project.join("a");
        let ln_file = linked_project.join("a");

        // tests whether it does not end on slash
        assert_eq!(
            absolute_and_canonicalized(&file).unwrap().to_str(),
            file.canonicalize().unwrap().to_str()
        );

        assert_eq!(
            absolute_and_canonicalized(&ln_file).unwrap().to_str(),
            ln_file.canonicalize().unwrap().to_str()
        );
    }

    #[test]
    fn can_read_in_dir() {
        let dir = temp_dir_setup();
        let project_dir = dir.path().join("project");

        assert!(read_file(&project_dir, &project_dir.join("a")).is_ok());
        assert!(read_file(&project_dir, &project_dir.join("dir").join("b")).is_ok());
        assert!(read_file(&project_dir, &project_dir.join("dir").join("..").join("a")).is_ok());
        assert!(
            read_file(
                &project_dir,
                &project_dir.join(".").join("dir").join(".").join("b")
            )
            .is_ok()
        );
    }

    #[test]
    fn can_not_read_outside_dir() {
        let dir = temp_dir_setup();
        let project_dir = dir.path().join("project");

        // Not a file.
        assert!(read_file(&project_dir, &project_dir).is_err());

        // Not a file *and* now within base dir.
        assert!(read_file(&project_dir, &project_dir.join("..")).is_err());

        // Definitely not within base dir.
        assert!(read_file(&project_dir, Path::new("/etc/passwd")).is_err());

        // File path is not absolute.
        assert!(read_file(&project_dir, Path::new("project/a")).is_err());

        // Base dir is not absolute.
        assert!(read_file(Path::new("project"), &project_dir.join("a")).is_err());

        // File not exist.
        assert!(read_file(&project_dir, &project_dir.join("nonexistent")).is_err());
    }

    /// A file whose name is not UTF-8 (an old archive, a Latin-1 name) must not crash the daemon
    /// on every scan; it is left out, and its neighbors are listed.
    #[test]
    fn non_utf8_file_names_do_not_crash_the_scan() {
        use std::os::unix::ffi::OsStrExt;
        let project_dir = tempdir().expect("project").keep();
        fs::write(project_dir.join("fine.txt"), b"x").expect("file");
        // macOS refuses to create such names, so there is nothing to scan there.
        if fs::write(
            project_dir.join(std::ffi::OsStr::from_bytes(b"caf\xe9.txt")),
            b"y",
        )
        .is_err()
        {
            return;
        }
        let odd_dir = project_dir.join(std::ffi::OsStr::from_bytes(b"d\xffir"));
        if fs::create_dir(&odd_dir).is_err() || fs::write(odd_dir.join("in.txt"), b"z").is_err() {
            return;
        }
        let app_config = AppConfig {
            base_dir: project_dir.clone(),
            ..AppConfig::default()
        };
        let files = enumerate_non_ignored_files(&app_config);
        assert!(files.contains(&project_dir.join("fine.txt")));
        fs::remove_dir_all(project_dir).expect("cleanup");
    }

    /// The documented fix for images that a `.gitignore` hides (`teamtypev guide files`): a
    /// `.teamtypevignore` with a negation brings them back, in the same directory or at the
    /// root, and a `.gitignore` above the shared directory hides them to begin with.
    #[test]
    fn teamtypevignore_negation_brings_back_images_hidden_by_gitignore() {
        let parent = tempdir().expect("parent directory");
        let project_dir = parent.path().join("project");
        fs::create_dir_all(project_dir.join("design/draft")).expect("directories");
        for name in [
            "design/draft/plot.png",
            "design/draft/other.jpg",
            "design/top.png",
        ] {
            fs::write(project_dir.join(name), b"\x89PNG").expect("image");
        }
        let app_config = AppConfig {
            base_dir: project_dir.clone(),
            ..AppConfig::default()
        };
        let shared = |config: &AppConfig, name: &str| {
            enumerate_non_ignored_files(config).contains(&project_dir.join(name))
        };
        fs::write(project_dir.join(".gitignore"), b"design/draft/*.png\n").expect("gitignore");
        assert!(
            !shared(&app_config, "design/draft/plot.png"),
            "hidden by .gitignore"
        );
        assert!(shared(&app_config, "design/draft/other.jpg"));
        assert!(shared(&app_config, "design/top.png"));

        // In the subdirectory.
        fs::write(
            project_dir.join("design/draft/.teamtypevignore"),
            b"!*.png\n",
        )
        .expect("ignore");
        assert!(shared(&app_config, "design/draft/plot.png"), "brought back");
        fs::remove_file(project_dir.join("design/draft/.teamtypevignore")).expect("remove");
        assert!(!shared(&app_config, "design/draft/plot.png"));

        // At the root, naming the files.
        fs::write(
            project_dir.join(".teamtypevignore"),
            b"!design/draft/*.png\n",
        )
        .expect("ignore");
        assert!(
            shared(&app_config, "design/draft/plot.png"),
            "brought back from the root"
        );
        fs::remove_file(project_dir.join(".teamtypevignore")).expect("remove");
        fs::remove_file(project_dir.join(".gitignore")).expect("remove");

        // A .gitignore above the shared directory applies too.
        fs::write(parent.path().join(".gitignore"), b"*.png\n").expect("parent gitignore");
        assert!(
            !shared(&app_config, "design/top.png"),
            "hidden by the parent's .gitignore"
        );
        fs::write(project_dir.join(".teamtypevignore"), b"!*.png\n").expect("ignore");
        assert!(shared(&app_config, "design/top.png"));
        assert!(shared(&app_config, "design/draft/plot.png"));
    }

    #[test]
    fn obeys_teamtypevignore() {
        let dir = temp_dir_setup();
        let project_dir = dir.path().join("project");
        let teamtypevignore = project_dir.join(".teamtypevignore");

        fs::write(&teamtypevignore, b"a\n").expect("Failed to write .teamtypevignore");

        let app_config = AppConfig {
            base_dir: project_dir.clone(),
            ..Default::default()
        };

        assert!(
            ignored(&app_config, &project_dir.join("a")).unwrap(),
            "a should be ignored"
        );
        assert!(
            !ignored(&app_config, &project_dir.join("dir/b")).unwrap(),
            "b should be not ignored"
        );

        fs::write(&teamtypevignore, b"a\ndir\n").expect("Failed to write .teamtypevignore");

        assert!(
            ignored(&app_config, &project_dir.join("dir/b")).unwrap(),
            "now b should be ignored"
        );
    }

    #[test]
    fn fail_check_inside_base_dir() {
        let dir = temp_dir_setup();
        let project_dir = dir.path().join("project");

        // Not within the base dir.
        assert!(
            read_file(
                &project_dir,
                &project_dir.join("..").join("file-outside-of-project")
            )
            .is_err()
        );

        // It "starts" with the base dir, but it's not inside it.
        assert!(
            check_inside_base_dir_and_canonicalize(
                &project_dir,
                Path::new(&format!(
                    "{}{}",
                    project_dir.as_path().to_str().unwrap(),
                    "2/file"
                ))
            )
            .is_err()
        );
    }
}

#[cfg(test)]
mod dangling_symlink_tests {
    use super::*;
    #[test]
    fn write_does_not_follow_dangling_symlink() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().join("project");
        fs::create_dir(&base).unwrap();
        let outside = dir.path().join("outside-new");
        std::os::unix::fs::symlink(&outside, base.join("link")).unwrap();
        let r = write_file(&base, &base.join("link"), b"pwned");
        assert!(r.is_err(), "write succeeded");
        assert!(!outside.exists(), "escaped: wrote outside");
    }
    #[test]
    fn dangling_dir_symlink_create_escapes() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().join("project");
        fs::create_dir(&base).unwrap();
        let outside = dir.path().join("outdir");
        std::os::unix::fs::symlink(&outside, base.join("d")).unwrap();
        let _ = write_file(&base, &base.join("d/f"), b"pwned");
        assert!(!outside.exists(), "escaped: created dir outside");
    }
}

#[cfg(all(test, target_os = "linux"))]
mod toctou_tests {
    use super::*;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    /// A concurrent local actor swaps a checked directory for a symlink to outside the base
    /// directory between the sandbox check and the syscall.
    #[test]
    fn read_does_not_escape_when_dir_is_swapped_for_symlink() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().join("project");
        let outside = dir.path().join("outside");
        fs::create_dir_all(base.join("d")).unwrap();
        fs::create_dir(&outside).unwrap();
        fs::write(base.join("d/x"), b"inside").unwrap();
        fs::write(outside.join("x"), b"SECRET").unwrap();
        std::os::unix::fs::symlink(&outside, base.join("s")).unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let adversary = {
            let (stop, a, b) = (stop.clone(), base.join("d"), base.join("s"));
            std::thread::spawn(move || {
                while !stop.load(Ordering::Relaxed) {
                    rustix::fs::renameat_with(CWD, &a, CWD, &b, rustix::fs::RenameFlags::EXCHANGE)
                        .unwrap();
                }
            })
        };
        let mut escaped = false;
        for _ in 0..20_000 {
            if let Ok(bytes) = read_file(&base, &base.join("d/x"))
                && bytes == b"SECRET"
            {
                escaped = true;
                break;
            }
        }
        stop.store(true, Ordering::Relaxed);
        adversary.join().unwrap();
        assert!(!escaped, "escaped: read a file outside the base directory");
    }

    /// Another program swaps a shared file for a symbolic link to a file outside the base
    /// directory, at any point of the daemon's replacing or removing that file. The daemon
    /// returns the bytes it took out of the way to be merged into the shared document: they must
    /// never be those of the file outside.
    #[test]
    fn taken_bytes_are_not_read_through_a_symlink_swapped_in() {
        for removing in [false, true] {
            for after in 0..40 {
                let dir = tempfile::tempdir().unwrap();
                let base = dir.path().join("project");
                let secret = dir.path().join("secret");
                fs::create_dir(&base).unwrap();
                fs::write(base.join("a"), b"inside").unwrap();
                fs::write(&secret, b"SECRET").unwrap();
                let (file, target) = (base.join("a"), secret.clone());
                fault::arm_at_any_point(
                    &base,
                    after,
                    fault::Action::Outside(Box::new(move || {
                        // The file may be out of the way at this point.
                        let _ = fs::remove_file(&file);
                        std::os::unix::fs::symlink(&target, &file).unwrap();
                    })),
                );
                let taken = if removing {
                    remove_file_returning(&base, &base.join("a"), None)
                        .ok()
                        .map(|(bytes, _)| bytes)
                } else {
                    replace_file_keeping(&base, &base.join("a"), b"new", Some("displaced-"), None)
                        .ok()
                        .and_then(|(displaced, _)| displaced)
                };
                fault::disarm();
                assert_ne!(
                    taken.as_deref(),
                    Some(b"SECRET".as_slice()),
                    "removing {removing}, swapped at point {after}"
                );
                assert_eq!(fs::read(&secret).unwrap(), b"SECRET");
            }
        }
    }
}

#[cfg(test)]
mod walk_contract_tests {
    use super::*;

    /// The trusted contract of the `ignore` walk used by the proof: it yields only paths below
    /// the base directory, built from directory entry names, and never descends into a symlink.
    #[test]
    fn walk_does_not_follow_symlinks() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().join("project");
        let outside = dir.path().join("outside");
        fs::create_dir_all(base.join("d")).unwrap();
        fs::create_dir(&outside).unwrap();
        fs::write(base.join("d/x"), b"x").unwrap();
        fs::write(outside.join("secret"), b"s").unwrap();
        std::os::unix::fs::symlink(&outside, base.join("dirlink")).unwrap();
        std::os::unix::fs::symlink(outside.join("secret"), base.join("filelink")).unwrap();
        let config = AppConfig {
            base_dir: base.clone(),
            ..Default::default()
        };
        let files = enumerate_non_ignored_files(&config);
        for file in &files {
            let relative = file.strip_prefix(&base).unwrap();
            assert!(
                relative
                    .components()
                    .all(|c| matches!(c, Component::Normal(_)))
            );
            assert!(
                *file == base.join("dirlink") || !file.starts_with(base.join("dirlink")),
                "descended: {file:?}"
            );
        }
        assert!(files.contains(&base.join("d/x")));
        // The symlink itself is yielded; reading it must still fail the sandbox check.
        assert!(files.contains(&base.join("filelink")));
        assert!(read_file(&base, &base.join("filelink")).is_err());
    }
    /// A process that dies after creating the staged file of a replacement and before filling it
    /// leaves no file that a restart could take for the displaced text of a user: a restart reads
    /// every file named for displaced bytes as an outside edit, and an empty one deletes the
    /// shared text.
    #[test]
    fn a_death_before_the_staged_file_is_filled_leaves_nothing_named_displaced() {
        for after in 0..8 {
            let dir = tempfile::tempdir().unwrap();
            let base = dir.path().to_path_buf();
            fs::write(base.join("a"), b"old").unwrap();
            fault::arm(&base, after, true);
            let _ = replace_file_keeping(
                &base,
                &base.join("a"),
                b"new",
                Some("displaced-"),
                Some(b"old"),
            );
            fault::disarm();
            let on_disk = fs::read(base.join("a")).unwrap();
            let Ok(entries) = fs::read_dir(base.join(".teamtypev")) else {
                continue;
            };
            for entry in entries {
                let path = entry.unwrap().path();
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                if name.starts_with("displaced-") && !name.ends_with("base") {
                    // Only a file with all its bytes: the new text (killed before the swap) or
                    // the old (displaced by it).
                    let bytes = fs::read(&path).unwrap();
                    assert!(
                        bytes == b"new" || bytes == b"old",
                        "death at change {after}: {name} holds {bytes:?}, the file {on_disk:?}"
                    );
                }
            }
        }
    }
}
