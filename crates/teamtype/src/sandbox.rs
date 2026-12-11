// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 axelmartensson <axel.martensson@hotmail.com>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! 👮🚨🚓
//! The functions in this module are supposed to prevent file I/O outside the base directory.
//! All our file I/O should go through them.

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

/// A point in the daemon's disk access where tests can inject a fault.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Point {
    /// Before a change of the disk.
    Change,
    /// Between the system calls of one change.
    Mid,
    /// Before a look at the disk.
    Look,
}

/// Test fault injection. At a chosen point (see `Point`) of the disk access under a directory,
/// an armed fault makes the access fail, or kills the process there (every later change fails
/// too), or lets another program change the disk right then.
#[cfg(test)]
pub mod fault {
    use super::Point;
    use std::cell::RefCell;
    use std::path::{Path, PathBuf};

    pub enum Action {
        /// Never at a look: a failure due there happens at the next change.
        Fail,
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

    pub fn check(base_dir: &Path, point: Point) -> anyhow::Result<()> {
        let outside = ARMED.with(|armed| {
            let mut armed = armed.borrow_mut();
            let Some(armed) = armed.as_mut().filter(|armed| armed.dir == base_dir) else {
                return Ok(None);
            };
            let crash = matches!(armed.action, Some(Action::Crash));
            if armed.fired {
                if crash && point != Point::Look {
                    anyhow::bail!("injected crash: the process is gone");
                }
                return Ok(None);
            }
            if (point != Point::Change && !armed.every_point) || (point == Point::Look && crash) {
                return Ok(None);
            }
            if armed.remaining > 0 {
                armed.remaining -= 1;
                return Ok(None);
            }
            if point == Point::Look && matches!(armed.action, Some(Action::Fail)) {
                // Looks do not fail: the failure waits for the next change.
                return Ok(None);
            }
            armed.fired = true;
            if std::env::var_os("RACE_DEBUG").is_some() {
                let trace = std::backtrace::Backtrace::force_capture().to_string();
                let frames: Vec<&str> = trace
                    .lines()
                    .map(str::trim)
                    .filter(|line| line.starts_with("at ./src/"))
                    .skip(4)
                    .take(6)
                    .collect();
                eprintln!("FAULT at a {point:?} point: {}", frames.join(" < "));
            }
            match armed.action.take() {
                Some(Action::Outside(outside)) => Ok(Some(outside)),
                action => {
                    armed.action = action;
                    anyhow::bail!("injected I/O fault")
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

/// Every access of the disk passes points like this one, so that tests can fail it there.
#[cfg_attr(not(test), expect(clippy::unnecessary_wraps))]
fn at(absolute_base_dir: &Path, point: Point) -> Result<()> {
    #[cfg(test)]
    fault::check(absolute_base_dir, point)?;
    #[cfg(not(test))]
    let _ = (absolute_base_dir, point);
    Ok(())
}

fn io_point(absolute_base_dir: &Path) -> Result<()> {
    at(absolute_base_dir, Point::Change)
}

fn mid_point(absolute_base_dir: &Path) -> Result<()> {
    at(absolute_base_dir, Point::Mid)
}

fn look_point(absolute_base_dir: &Path) -> Result<()> {
    at(absolute_base_dir, Point::Look)
}

pub fn read_file(absolute_base_dir: &Path, absolute_file_path: &Path) -> Result<Vec<u8>> {
    look_point(absolute_base_dir)?;
    let mut file = open_beneath(absolute_base_dir, absolute_file_path, OFlags::RDONLY)?;
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// Writes content to a file, creating the parent directories, if they don't exist.
pub fn write_file(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
) -> Result<()> {
    io_point(absolute_base_dir)?;
    let canonical_file_path =
        check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_file_path)?;

    // Create the parent directory(s), if necessary.
    let parent_dir = canonical_file_path
        .parent()
        .expect("Failed to get parent directory");
    create_dir_all(absolute_base_dir, parent_dir)?;

    // `absolute_and_canonicalized` treats a dangling symlink as a missing file, so the final
    // component must not be followed: it could point outside the base directory.
    let mut file = open_beneath(
        absolute_base_dir,
        &canonical_file_path,
        OFlags::WRONLY | OFlags::CREATE | OFlags::TRUNC,
    )?;
    mid_point(absolute_base_dir)?;
    file.write_all(content)?;
    Ok(())
}

/// Atomically replaces a file and returns the bytes it replaced.
/// Keeping the displaced file prevents a concurrent Git checkout from disappearing between
/// the daemon's last read and its write. Existing permissions are preserved.
pub fn replace_file(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
) -> Result<Option<Vec<u8>>> {
    io_point(absolute_base_dir)?;
    replace_file_keeping(absolute_base_dir, absolute_file_path, content, None, None)
        .map(|(displaced, _)| displaced)
}

/// What the staged name of `replace_file_keeping` holds.
#[derive(PartialEq, Eq)]
enum Staged {
    /// The new bytes: nothing was exchanged.
    New,
    /// The bytes the file had.
    Displaced,
    /// Nothing: the staged file was moved to a name that had no file.
    Gone,
}

/// Like `replace_file`. With a `keep_prefix`, the displaced file also stays in `.teamtypev` under
/// a name starting with it, and its path is returned: a kill before the caller has saved the
/// displaced bytes elsewhere then cannot lose them. `base` (the content the caller last read) is
/// stored next to it as `<name>.base` before the swap. The caller removes both afterwards
/// (`remove_displaced`).
pub fn replace_file_keeping(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
    keep_prefix: Option<&str>,
    base: Option<&[u8]>,
) -> Result<(Option<Vec<u8>>, Option<PathBuf>)> {
    io_point(absolute_base_dir)?;
    let path = check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_file_path)?;
    let parent = path.parent().context("File has no parent")?;
    create_dir_all(absolute_base_dir, parent)?;
    let metadata_dir = absolute_base_dir.join(".teamtypev");
    create_dir_all(absolute_base_dir, &metadata_dir)?;
    mid_point(absolute_base_dir)?;
    // Kept until removed below: a process that dies half-way leaves what it had staged.
    let (file, staged) = tempfile::Builder::new()
        .prefix(keep_prefix.unwrap_or(".tmp"))
        .tempfile_in(&metadata_dir)?
        .keep()?;
    let sidecar = keep_prefix
        .and(base)
        .map(|base| (sidecar_of(&staged), base));
    let mut holds = Staged::New;
    let result = exchange(
        absolute_base_dir,
        &path,
        content,
        file,
        &staged,
        sidecar
            .as_ref()
            .map(|(sidecar, base)| (sidecar.as_path(), *base)),
        &mut holds,
    );
    // Displaced bytes the caller asked to keep stay also when they could not be read back: they
    // may be the only copy of what another program wrote.
    let keep = keep_prefix.is_some() && holds == Staged::Displaced;
    if !keep && mid_point(absolute_base_dir).is_ok() {
        let _ = fs::remove_file(&staged);
        let _ = fs::remove_file(sidecar_of(&staged));
    }
    result.map(|displaced| (displaced, keep.then_some(staged)))
}

fn sidecar_of(staged: &Path) -> PathBuf {
    let mut name = staged.as_os_str().to_owned();
    name.push(".base");
    PathBuf::from(name)
}

/// Fills the staged file and exchanges it with the file at `path`; the bytes that were there.
fn exchange(
    absolute_base_dir: &Path,
    path: &Path,
    content: &[u8],
    mut file: File,
    staged: &Path,
    sidecar: Option<(&Path, &[u8])>,
    holds: &mut Staged,
) -> Result<Option<Vec<u8>>> {
    file.write_all(content)?;
    if let Some((sidecar, base)) = sidecar {
        mid_point(absolute_base_dir)?;
        fs::write(sidecar, base)?;
    }
    let (dir, name) = open_parent_beneath(absolute_base_dir, path)?;
    if let Ok(stat) = rustix::fs::statat(&dir, &name, AtFlags::SYMLINK_NOFOLLOW) {
        // `st_mode` is `u16` on macOS and `u32` elsewhere.
        #[cfg(target_vendor = "apple")]
        let mode = u32::from(stat.st_mode);
        #[cfg(not(target_vendor = "apple"))]
        let mode = stat.st_mode;
        file.set_permissions(fs::Permissions::from_mode(mode & 0o7777))?;
    }
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    ))]
    loop {
        mid_point(absolute_base_dir)?;
        match rustix::fs::renameat_with(CWD, staged, &dir, &name, rustix::fs::RenameFlags::EXCHANGE)
        {
            Ok(()) => {
                *holds = Staged::Displaced;
                mid_point(absolute_base_dir)?;
                return read_no_follow(staged).map(Some);
            }
            Err(rustix::io::Errno::NOENT) => {
                mid_point(absolute_base_dir)?;
                match rustix::fs::renameat_with(
                    CWD,
                    staged,
                    &dir,
                    &name,
                    rustix::fs::RenameFlags::NOREPLACE,
                ) {
                    Ok(()) => {
                        *holds = Staged::Gone;
                        return Ok(None);
                    }
                    Err(rustix::io::Errno::EXIST) => {}
                    Err(error) => return Err(error.into()),
                }
            }
            Err(error) => return Err(error.into()),
        }
    }
    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    )))]
    {
        let _ = (dir, name, staged, holds);
        Err(anyhow::anyhow!(
            "Atomic file exchange is unsupported on this platform"
        ))
    }
}

/// Reads a file the daemon moved into `.teamtypev`. What was moved may be a symbolic link that
/// another program put in the file's place; following it would read outside the base directory.
fn read_no_follow(path: &Path) -> Result<Vec<u8>> {
    let fd = rustix::fs::openat(
        CWD,
        path,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )?;
    let mut bytes = Vec::new();
    File::from(fd).read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// Removes a displaced file kept by `replace_file_keeping` and its stored base.
pub fn remove_displaced(absolute_base_dir: &Path, kept: &Path) {
    if mid_point(absolute_base_dir).is_ok() {
        let _ = fs::remove_file(kept);
    }
    if mid_point(absolute_base_dir).is_ok() {
        let _ = fs::remove_file(sidecar_of(kept));
    }
}

/// The entries of a directory, sorted by name; none if it cannot be read.
pub fn list_dir(absolute_base_dir: &Path, absolute_dir_path: &Path) -> Vec<PathBuf> {
    if look_point(absolute_base_dir).is_err() {
        return vec![];
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(absolute_dir_path)
        .into_iter()
        .flatten()
        .filter_map(|entry| Some(entry.ok()?.path()))
        .collect();
    entries.sort();
    entries
}

pub fn append_file(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    content: &[u8],
) -> Result<()> {
    io_point(absolute_base_dir)?;
    let mut file = open_beneath(
        absolute_base_dir,
        absolute_file_path,
        OFlags::WRONLY | OFlags::APPEND,
    )?;
    // A process that dies while appending can leave part of the bytes.
    #[cfg(test)]
    let content = {
        let (head, tail) = content.split_at(content.len() / 2);
        file.write_all(head)?;
        mid_point(absolute_base_dir)?;
        tail
    };
    file.write_all(content)?;
    Ok(())
}

pub fn rename_file(
    absolute_base_dir: &Path,
    absolute_file_path_old: &Path,
    absolute_file_path_new: &Path,
) -> Result<()> {
    io_point(absolute_base_dir)?;
    let (old_dir, old_name) = open_parent_beneath(absolute_base_dir, absolute_file_path_old)?;
    let (new_dir, new_name) = open_parent_beneath(absolute_base_dir, absolute_file_path_new)?;
    rustix::fs::renameat(&old_dir, &old_name, &new_dir, &new_name)?;
    Ok(())
}

pub fn remove_file(absolute_base_dir: &Path, absolute_file_path: &Path) -> Result<()> {
    io_point(absolute_base_dir)?;
    let (dir, name) = open_parent_beneath(absolute_base_dir, absolute_file_path)?;
    rustix::fs::unlinkat(&dir, &name, AtFlags::empty())?;
    Ok(())
}

/// Removes a file and returns the bytes that were removed. The file is first renamed into
/// `.teamtypev`, so bytes an outside process writes to that name later make a new file, and the
/// bytes returned are exactly those that were removed (unlike read-then-unlink, which loses a
/// write landing between the two). With a `keep_prefix`, the file stays there under a name
/// starting with it, and its path is returned: the caller removes it (`remove_displaced`) or
/// puts it back (`restore_taken`), and a process that dies before that leaves the bytes where
/// the next one finds them.
pub fn remove_file_returning(
    absolute_base_dir: &Path,
    absolute_file_path: &Path,
    keep_prefix: Option<&str>,
) -> Result<(Vec<u8>, Option<PathBuf>)> {
    io_point(absolute_base_dir)?;
    let path = check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_file_path)?;
    let metadata_dir = absolute_base_dir.join(".teamtypev");
    create_dir_all(absolute_base_dir, &metadata_dir)?;
    let (dir, name) = open_parent_beneath(absolute_base_dir, &path)?;
    mid_point(absolute_base_dir)?;
    // Kept until removed below: a process that dies half-way leaves what it had taken.
    let taken = tempfile::Builder::new()
        .prefix(keep_prefix.unwrap_or(".removed"))
        .tempfile_in(&metadata_dir)?
        .into_temp_path()
        .keep()?;
    // Replaces the reserved empty temporary file.
    let moved = mid_point(absolute_base_dir)
        .and_then(|()| Ok(rustix::fs::renameat(&dir, &name, CWD, &taken)?));
    if let Err(error) = moved {
        if mid_point(absolute_base_dir).is_ok() {
            let _ = fs::remove_file(&taken);
        }
        return Err(error);
    }
    match mid_point(absolute_base_dir).and_then(|()| read_no_follow(&taken)) {
        Ok(bytes) if keep_prefix.is_some() => Ok((bytes, Some(taken))),
        Ok(bytes) => {
            // A leftover is clutter; the caller must still get the bytes.
            if mid_point(absolute_base_dir).is_ok() {
                let _ = fs::remove_file(&taken);
            }
            Ok((bytes, None))
        }
        Err(error) => {
            // Not a regular file we can read: put it back.
            if mid_point(absolute_base_dir).is_ok() {
                let _ = put_back(&taken, &dir, &name);
            }
            Err(error)
        }
    }
}

/// Moves what `remove_file_returning` took back to its name, unless a new file is there by now
/// (where the system can tell): that one is another program's and stays.
fn put_back(taken: &Path, dir: &OwnedFd, name: &Path) -> rustix::io::Result<()> {
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    ))]
    let result =
        rustix::fs::renameat_with(CWD, taken, dir, name, rustix::fs::RenameFlags::NOREPLACE);
    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    )))]
    let result = rustix::fs::renameat(CWD, taken, dir, name);
    result
}

/// Puts a file taken with `remove_file_returning` back at its name; fails if a file is there by
/// now.
pub fn restore_taken(
    absolute_base_dir: &Path,
    taken: &Path,
    absolute_file_path: &Path,
) -> Result<()> {
    io_point(absolute_base_dir)?;
    let path = check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_file_path)?;
    create_dir_all(
        absolute_base_dir,
        path.parent().context("File has no parent")?,
    )?;
    let (dir, name) = open_parent_beneath(absolute_base_dir, &path)?;
    Ok(put_back(taken, &dir, &name)?)
}

pub fn create_dir(absolute_base_dir: &Path, absolute_dir_path: &Path) -> Result<()> {
    io_point(absolute_base_dir)?;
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

pub fn create_dir_all(absolute_base_dir: &Path, absolute_dir_path: &Path) -> Result<()> {
    io_point(absolute_base_dir)?;
    let (mut dir, relative) = open_base_and_relative(absolute_base_dir, absolute_dir_path)?;
    for component in relative.components() {
        match rustix::fs::mkdirat(&dir, component.as_os_str(), Mode::from_raw_mode(0o777)) {
            Ok(()) | Err(rustix::io::Errno::EXIST) => {}
            Err(error) => return Err(error.into()),
        }
        dir = open_dir_nofollow(&dir, component.as_os_str())?;
    }
    Ok(())
}

/// What a path holds, found without following a symbolic link at any component.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    File,
    Dir,
    Socket,
    /// A symbolic link, a pipe, a device.
    Other,
}

/// What `look_no_follow` found: the kind of a path and its permission bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry {
    pub kind: Kind,
    pub mode: Mode,
}

/// The plain names of `relative`, a path from the base directory on: no `..`, no root.
fn plain_names(relative: &Path) -> Result<Vec<&std::ffi::OsStr>> {
    relative
        .components()
        .map(|component| match component {
            Component::Normal(name) => Ok(name),
            other => bail!("{other:?} is not a plain name in {}", relative.display()),
        })
        .collect()
}

/// Opens the directory that `names` lead to from the base directory. No component is a followed
/// symbolic link, so something that replaced one of them cannot redirect what follows. Unlike
/// the functions above, which accept any path inside the base directory and resolve links on the
/// way, this one is for paths the daemon itself names under the base directory.
fn open_dir_beneath(base_dir: &Path, names: &[&std::ffi::OsStr]) -> Result<OwnedFd> {
    let mut dir = rustix::fs::openat(
        CWD,
        base_dir,
        OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC,
        Mode::empty(),
    )?;
    for name in names {
        dir = open_dir_nofollow(&dir, name)?;
    }
    Ok(dir)
}

/// The directory `relative` leads to and the last name of it.
fn open_parent_of(base_dir: &Path, relative: &Path) -> Result<(OwnedFd, std::ffi::OsString)> {
    let names = plain_names(relative)?;
    let (name, parents) = names
        .split_last()
        .context("A path inside the base directory needs a name")?;
    Ok((open_dir_beneath(base_dir, parents)?, (*name).to_owned()))
}

/// Whether the base directory is still the one it was: another directory at its path (a mount,
/// a copy that took its place) has another identity.
pub fn base_identity(base_dir: &Path) -> Result<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    look_point(base_dir)?;
    let meta = fs::metadata(base_dir)?;
    anyhow::ensure!(meta.is_dir(), "{} is not a directory", base_dir.display());
    Ok((meta.dev(), meta.ino()))
}

/// What `relative` (a path from the base directory on) holds; `None` if it is not there.
/// A symbolic link is reported as `Kind::Other`, and one on the way is an error.
pub fn look_no_follow(base_dir: &Path, relative: &Path) -> Result<Option<Entry>> {
    look_point(base_dir)?;
    let (dir, name) = match open_parent_of(base_dir, relative) {
        Ok(found) => found,
        Err(error) if is_not_found(&error) => return Ok(None),
        Err(error) => return Err(error),
    };
    match rustix::fs::statat(&dir, &name, AtFlags::SYMLINK_NOFOLLOW) {
        Ok(stat) => Ok(Some(Entry {
            kind: match rustix::fs::FileType::from_raw_mode(stat.st_mode) {
                rustix::fs::FileType::RegularFile => Kind::File,
                rustix::fs::FileType::Directory => Kind::Dir,
                rustix::fs::FileType::Socket => Kind::Socket,
                _ => Kind::Other,
            },
            mode: Mode::from_raw_mode(stat.st_mode & 0o7777),
        })),
        Err(rustix::io::Errno::NOENT) => Ok(None),
        Err(error) => Err(error.into()),
    }
}

/// The bytes of the regular file at `relative` (see `look_no_follow`), or `None` when it has
/// more than `max_len`. Never blocks on a pipe that was put in the file's place.
pub fn read_small_beneath(
    base_dir: &Path,
    relative: &Path,
    max_len: usize,
) -> Result<Option<Vec<u8>>> {
    look_point(base_dir)?;
    let (dir, name) = open_parent_of(base_dir, relative)?;
    let fd = rustix::fs::openat(
        &dir,
        &name,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    )?;
    anyhow::ensure!(
        rustix::fs::FileType::from_raw_mode(rustix::fs::fstat(&fd)?.st_mode)
            == rustix::fs::FileType::RegularFile,
        "{} is not a regular file",
        relative.display()
    );
    let mut bytes = Vec::new();
    File::from(fd)
        .take(max_len as u64 + 1)
        .read_to_end(&mut bytes)?;
    Ok((bytes.len() <= max_len).then_some(bytes))
}

/// Makes the directory `relative` with exactly `mode` (until it has it, the umask has narrowed it,
/// never widened it); its parent must exist. A directory that is there already is left as it is,
/// and the result is whether this call made it. Something else there, such as a symbolic link, is
/// an error.
pub fn create_dir_beneath(base_dir: &Path, relative: &Path, mode: Mode) -> Result<bool> {
    io_point(base_dir)?;
    let (dir, name) = open_parent_of(base_dir, relative)?;
    let created = match rustix::fs::mkdirat(&dir, &name, mode) {
        Ok(()) => true,
        Err(rustix::io::Errno::EXIST) => false,
        Err(error) => return Err(error.into()),
    };
    mid_point(base_dir)?;
    let opened = open_dir_nofollow(&dir, &name)?;
    if created {
        // The umask may have narrowed the mode that `mkdirat` was given.
        rustix::fs::fchmod(&opened, mode)?;
    }
    Ok(created)
}

/// Sets the permission bits of the directory `relative`, not following a symbolic link.
pub fn set_dir_mode_beneath(base_dir: &Path, relative: &Path, mode: Mode) -> Result<()> {
    io_point(base_dir)?;
    let (dir, name) = open_parent_of(base_dir, relative)?;
    Ok(rustix::fs::fchmod(open_dir_nofollow(&dir, &name)?, mode)?)
}

/// Fills the private file `staged` and links it to `name`; whether `name` was free.
fn fill_and_link(
    base_dir: &Path,
    dir: &OwnedFd,
    (fd, staged): (OwnedFd, &std::ffi::OsStr),
    name: &std::ffi::OsStr,
    content: &[u8],
    mode: Mode,
) -> Result<bool> {
    let mut file = File::from(fd);
    file.write_all(content)?;
    mid_point(base_dir)?;
    rustix::fs::fchmod(&file, mode)?;
    file.sync_all()?;
    mid_point(base_dir)?;
    match rustix::fs::linkat(dir, staged, dir, name, AtFlags::empty()) {
        Ok(()) => Ok(true),
        Err(rustix::io::Errno::EXIST) => Ok(false),
        Err(error) => Err(error.into()),
    }
}

/// Makes the file `relative` with exactly `content` and `mode`, all at once: no reader, and no
/// process that dies half-way, sees a file with part of it or with other permissions. A file
/// that is there already is never replaced, and the result is whether this call made the file.
/// The bytes go to a private file next to it first, which is then linked to the name and
/// removed; the parent must exist.
pub fn create_file_beneath(
    base_dir: &Path,
    relative: &Path,
    content: &[u8],
    mode: Mode,
) -> Result<bool> {
    io_point(base_dir)?;
    let (dir, name) = open_parent_of(base_dir, relative)?;
    let staged = std::ffi::OsString::from(format!(".repair-{:016x}", rand::rng().random::<u64>()));
    let fd = rustix::fs::openat(
        &dir,
        &staged,
        OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::RUSR | Mode::WUSR,
    )?;
    let linked = fill_and_link(base_dir, &dir, (fd, &staged), &name, content, mode);
    // A process that dies before this leaves the private file: harmless, and never at the name.
    if mid_point(base_dir).is_ok() {
        let _ = rustix::fs::unlinkat(&dir, &staged, AtFlags::empty());
    }
    linked
}

pub fn exists(absolute_base_dir: &Path, absolute_file_path: &Path) -> Result<bool> {
    look_point(absolute_base_dir)?;
    let canonical_file_path =
        check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_file_path)?;
    Ok(canonical_file_path.exists())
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

/// Opens the canonical base directory and returns the checked path relative to it.
fn open_base_and_relative(base_dir: &Path, path: &Path) -> Result<(OwnedFd, PathBuf)> {
    let canonical_path = check_inside_base_dir_and_canonicalize(base_dir, path)?;
    let canonical_base_dir = absolute_and_canonicalized(base_dir)?;
    let relative = canonical_path
        .strip_prefix(&canonical_base_dir)?
        .to_path_buf();
    let dir = rustix::fs::openat(
        CWD,
        &canonical_base_dir,
        OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC,
        Mode::empty(),
    )?;
    Ok((dir, relative))
}

fn open_dir_nofollow(dir: &OwnedFd, name: &std::ffi::OsStr) -> Result<OwnedFd> {
    Ok(rustix::fs::openat(
        dir,
        name,
        OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::RDONLY | OFlags::CLOEXEC,
        Mode::empty(),
    )?)
}

/// Opens the parent directory of a checked path one component at a time without following
/// symlinks, so a concurrent swap of a directory for a symlink between the check and the
/// syscall cannot redirect the operation outside the base directory. Returns the final name.
fn open_parent_beneath(base_dir: &Path, path: &Path) -> Result<(OwnedFd, PathBuf)> {
    let (mut dir, relative) = open_base_and_relative(base_dir, path)?;
    let name = relative
        .file_name()
        .context("Path has no file name inside the base directory")?
        .into();
    if let Some(parent) = relative.parent() {
        for component in parent.components() {
            dir = open_dir_nofollow(&dir, component.as_os_str())?;
        }
    }
    Ok((dir, name))
}

/// Whether a sandbox call failed because the file, or a directory on the way to it, is missing.
///
/// The sandbox opens files with system calls whose error is an [`rustix::io::Errno`], which does
/// not downcast to [`std::io::Error`]: ask here instead of comparing error kinds at the caller.
#[must_use]
pub fn is_not_found(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| {
        cause
            .downcast_ref::<rustix::io::Errno>()
            .is_some_and(|errno| *errno == rustix::io::Errno::NOENT)
            || cause
                .downcast_ref::<std::io::Error>()
                .is_some_and(|io| io.kind() == std::io::ErrorKind::NotFound)
    })
}

/// Opens a checked path beneath the base directory; no component, including the last, is a
/// followed symlink.
fn open_beneath(base_dir: &Path, path: &Path, flags: OFlags) -> Result<File> {
    let (dir, name) = open_parent_beneath(base_dir, path)?;
    let fd = rustix::fs::openat(
        &dir,
        &name,
        flags | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::from_raw_mode(0o666),
    )?;
    Ok(File::from(fd))
}

fn check_inside_base_dir_and_canonicalize(base_dir: &Path, path: &Path) -> Result<PathBuf> {
    let canonical_base_dir = absolute_and_canonicalized(base_dir)?;
    let canonical_path = absolute_and_canonicalized(path)?;

    if !canonical_path.starts_with(&canonical_base_dir) {
        let canonical_path_str = &canonical_path.display();
        let canonical_base_dir_str = &canonical_base_dir.display();
        bail!(
            "File path {canonical_path_str} is not inside the base directory {canonical_base_dir_str}"
        );
    }

    Ok(canonical_path)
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
}

#[cfg(test)]
mod beneath_tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use tempfile::tempdir;

    /// A missing `doc` makes the append fail, which is what makes the next save a full one. An
    /// append that created the file would leave one holding only the newest changes.
    #[test]
    fn appending_does_not_create_a_missing_file() -> Result<()> {
        let dir = tempdir()?;
        let file = dir.path().join("doc");
        assert!(append_file(dir.path(), &file, b"more").is_err());
        assert!(!file.exists());
        fs::write(&file, b"saved")?;
        append_file(dir.path(), &file, b"more")?;
        assert_eq!(fs::read(&file)?, b"savedmore");
        Ok(())
    }

    #[test]
    fn a_file_is_made_with_its_mode_and_never_replaced() -> Result<()> {
        let dir = tempdir()?;
        let name = Path::new("key");
        assert!(create_file_beneath(
            dir.path(),
            name,
            b"first",
            Mode::RUSR | Mode::WUSR
        )?);
        assert!(!create_file_beneath(
            dir.path(),
            name,
            b"second",
            Mode::RWXU
        )?);
        let path = dir.path().join(name);
        assert_eq!(fs::read(&path)?, b"first");
        assert_eq!(fs::metadata(&path)?.permissions().mode() & 0o7777, 0o600);
        // Nothing else is left in the directory.
        assert_eq!(fs::read_dir(dir.path())?.count(), 1);
        Ok(())
    }

    /// A file or directory made with a mode the usual umask narrows (group write) has the mode
    /// asked for.
    #[test]
    fn the_mode_is_exact_whatever_the_umask() -> Result<()> {
        let dir = tempdir()?;
        let mode = Mode::RWXU | Mode::RWXG | Mode::ROTH | Mode::XOTH;
        create_file_beneath(dir.path(), Path::new("shim"), b"#!/bin/sh\n", mode)?;
        create_dir_beneath(dir.path(), Path::new("bin"), mode)?;
        for name in ["shim", "bin"] {
            assert_eq!(
                fs::metadata(dir.path().join(name))?.permissions().mode() & 0o7777,
                0o775
            );
        }
        Ok(())
    }

    /// Killed at any point of making a file, the name holds all of the bytes or nothing.
    #[test]
    fn a_file_is_there_whole_or_not_at_all() -> Result<()> {
        let mut points = 0;
        for after in 0..8 {
            let dir = tempdir()?;
            fault::arm_at_any_point(dir.path(), after, fault::Action::Crash);
            let result = create_file_beneath(
                dir.path(),
                Path::new("key"),
                &[3; 64],
                Mode::RUSR | Mode::WUSR,
            );
            let fired = fault::disarm();
            let path = dir.path().join("key");
            match fs::read(&path) {
                Ok(bytes) => {
                    assert_eq!(bytes, [3; 64], "after {after} points");
                    assert_eq!(fs::metadata(&path)?.permissions().mode() & 0o7777, 0o600);
                }
                Err(_) => assert!(fired && result.is_err(), "after {after} points"),
            }
            points += usize::from(fired);
        }
        assert!(points >= 3, "the faults went off at {points} points only");
        Ok(())
    }

    #[test]
    fn nothing_is_made_through_a_link() -> Result<()> {
        let dir = tempdir()?;
        let base = dir.path().join("base");
        let outside = dir.path().join("outside");
        fs::create_dir(&base)?;
        fs::create_dir(&outside)?;
        // A link instead of the directory.
        symlink(&outside, base.join(".teamtypev"))?;
        let key = Path::new(".teamtypev/key");
        assert!(create_file_beneath(&base, key, b"x", Mode::RUSR).is_err());
        assert!(create_dir_beneath(&base, Path::new(".teamtypev/bin"), Mode::RWXU).is_err());
        assert!(set_dir_mode_beneath(&base, Path::new(".teamtypev"), Mode::RWXU).is_err());
        assert!(look_no_follow(&base, key).is_err());
        assert_eq!(
            look_no_follow(&base, Path::new(".teamtypev"))?.map(|entry| entry.kind),
            Some(Kind::Other)
        );
        assert_eq!(fs::read_dir(&outside)?.count(), 0);
        // A link instead of the file, one that leads nowhere.
        fs::remove_file(base.join(".teamtypev"))?;
        fs::create_dir(base.join(".teamtypev"))?;
        symlink(outside.join("target"), base.join(".teamtypev/key"))?;
        assert!(!create_file_beneath(&base, key, b"x", Mode::RUSR)?);
        assert!(!outside.join("target").exists());
        assert!(read_small_beneath(&base, key, 100).is_err());
        assert_eq!(
            look_no_follow(&base, key)?.map(|entry| entry.kind),
            Some(Kind::Other)
        );
        // A link instead of the directory that is made.
        symlink(&outside, base.join(".teamtypev/bin"))?;
        assert!(create_dir_beneath(&base, Path::new(".teamtypev/bin"), Mode::RWXU).is_err());
        Ok(())
    }

    #[test]
    fn looking_tells_what_is_there() -> Result<()> {
        let dir = tempdir()?;
        let base = dir.path();
        fs::create_dir(base.join("d"))?;
        fs::write(base.join("d/f"), b"bytes")?;
        let socket = std::os::unix::net::UnixListener::bind(base.join("d/s"))?;
        fs::set_permissions(base.join("d/f"), fs::Permissions::from_mode(0o640))?;
        let kind = |path: &str| look_no_follow(base, Path::new(path)).map(|e| e.map(|e| e.kind));
        assert_eq!(kind("d")?, Some(Kind::Dir));
        assert_eq!(kind("d/f")?, Some(Kind::File));
        assert_eq!(kind("d/s")?, Some(Kind::Socket));
        assert_eq!(kind("d/none")?, None);
        assert_eq!(kind("none/f")?, None);
        assert_eq!(
            look_no_follow(base, Path::new("d/f"))?.map(|e| e.mode),
            Some(Mode::RUSR | Mode::WUSR | Mode::RGRP)
        );
        assert_eq!(
            read_small_beneath(base, Path::new("d/f"), 5)?,
            Some(b"bytes".to_vec())
        );
        assert_eq!(read_small_beneath(base, Path::new("d/f"), 4)?, None);
        assert!(kind("../x").is_err());
        drop(socket);
        Ok(())
    }

    /// A pipe in the place of a file is not opened for reading: that would wait for a writer.
    #[test]
    fn a_pipe_does_not_block_reading() -> Result<()> {
        let dir = tempdir()?;
        rustix::fs::mknodat(
            CWD,
            dir.path().join("pipe"),
            rustix::fs::FileType::Fifo,
            Mode::RUSR | Mode::WUSR,
            0,
        )?;
        assert_eq!(
            look_no_follow(dir.path(), Path::new("pipe"))?.map(|entry| entry.kind),
            Some(Kind::Other)
        );
        assert!(read_small_beneath(dir.path(), Path::new("pipe"), 10).is_err());
        Ok(())
    }

    #[test]
    fn a_made_directory_has_its_mode_and_an_existing_one_is_left() -> Result<()> {
        let dir = tempdir()?;
        assert!(create_dir_beneath(dir.path(), Path::new("d"), Mode::RWXU)?);
        fs::set_permissions(dir.path().join("d"), fs::Permissions::from_mode(0o750))?;
        assert!(!create_dir_beneath(dir.path(), Path::new("d"), Mode::RWXU)?);
        assert_eq!(
            fs::metadata(dir.path().join("d"))?.permissions().mode() & 0o7777,
            0o750
        );
        set_dir_mode_beneath(dir.path(), Path::new("d"), Mode::RWXU)?;
        assert_eq!(
            fs::metadata(dir.path().join("d"))?.permissions().mode() & 0o7777,
            0o700
        );
        // Its parent must be there.
        assert!(create_dir_beneath(dir.path(), Path::new("none/d"), Mode::RWXU).is_err());
        Ok(())
    }

    #[test]
    fn a_replaced_base_directory_has_another_identity() -> Result<()> {
        let dir = tempdir()?;
        let base = dir.path().join("base");
        fs::create_dir(&base)?;
        let before = base_identity(&base)?;
        assert_eq!(base_identity(&base)?, before);
        fs::rename(&base, dir.path().join("moved"))?;
        assert!(base_identity(&base).is_err());
        fs::create_dir(&base)?;
        assert_ne!(base_identity(&base)?, before);
        Ok(())
    }
}
