// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 axelmartensson <axel.martensson@hotmail.com>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! 👮🚨🚓
//! The functions in this module are supposed to prevent file I/O outside the base directory.
//! All our file I/O should go through them.

use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{Read, Write};
use std::os::fd::{AsFd, OwnedFd};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};

use anyhow::bail;
use anyhow::{Context, Result};
use ignore::WalkBuilder;
use path_clean::PathClean;
use rustix::fs::{AtFlags, CWD, Mode, OFlags};

use crate::config::AppConfig;
use crate::file_core::Look;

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
        /// The next look fails; nothing else does.
        FailLook,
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

    thread_local! {
        static HIDDEN: RefCell<Vec<u64>> = const { RefCell::new(vec![]) };
    }

    /// The files with these inode numbers are open in programs of another user: nobody can tell.
    pub fn hide_open(inodes: Vec<u64>) {
        HIDDEN.with(|hidden| hidden.replace(inodes));
    }

    pub fn is_open_hidden(inode: u64) -> bool {
        HIDDEN.with(|hidden| hidden.borrow().contains(&inode))
    }

    /// Whether the armed fault killed the process.
    pub fn fired_crash() -> bool {
        ARMED.with(|armed| {
            armed
                .borrow()
                .as_ref()
                .is_some_and(|armed| armed.fired && matches!(armed.action, Some(Action::Crash)))
        })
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
            let fails_looks = matches!(armed.action, Some(Action::FailLook));
            if (point != Point::Change && !armed.every_point)
                || (point == Point::Look && crash)
                || (point != Point::Look && fails_looks)
            {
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

pub(crate) fn io_point(absolute_base_dir: &Path) -> Result<()> {
    at(absolute_base_dir, Point::Change)
}

pub(crate) fn mid_point(absolute_base_dir: &Path) -> Result<()> {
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
    // Kept until removed below: a process that dies half-way leaves what it had staged.
    let (meta, file, mut staged) = create_in_metadata_dir(absolute_base_dir, ".tmp")?;
    let mut holds = Staged::New;
    let result = exchange(
        absolute_base_dir,
        &path,
        content,
        file,
        (&meta, &mut staged),
        keep_prefix.map(|prefix| (prefix, base)),
        &mut holds,
    );
    // Displaced bytes the caller asked to keep stay also when they could not be read back: they
    // may be the only copy of what another program wrote.
    let keep = keep_prefix.is_some() && holds == Staged::Displaced;
    if !keep && mid_point(absolute_base_dir).is_ok() {
        let _ = rustix::fs::unlinkat(&meta, &staged, AtFlags::empty());
        let _ = rustix::fs::unlinkat(&meta, sidecar_of(&staged), AtFlags::empty());
    }
    result.map(|displaced| {
        let kept = keep.then(|| absolute_base_dir.join(".teamtypev").join(&staged));
        (displaced, kept)
    })
}

/// Creates a new empty file, named `prefix` and random characters, in `.teamtypev` (made if
/// missing). Returns that directory, opened without following a symbolic link, the file, and its
/// name: whatever the caller then does with the name it does relative to the directory, so a
/// directory another program swaps in later never receives it.
fn create_in_metadata_dir(
    absolute_base_dir: &Path,
    prefix: &str,
) -> Result<(OwnedFd, File, OsString)> {
    use rand::RngExt;
    const CHARS: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";

    let metadata_dir = absolute_base_dir.join(".teamtypev");
    create_dir_all(absolute_base_dir, &metadata_dir)?;
    mid_point(absolute_base_dir)?;
    let meta: OwnedFd = open_beneath(
        absolute_base_dir,
        &metadata_dir,
        OFlags::DIRECTORY | OFlags::RDONLY,
    )?
    .into();
    mid_point(absolute_base_dir)?;
    let mut rng = rand::rng();
    loop {
        let mut name = OsString::from(prefix);
        let random: String =
            std::iter::repeat_with(|| char::from(CHARS[rng.random_range(0..CHARS.len())]))
                .take(8)
                .collect();
        name.push(random);
        match rustix::fs::openat(
            &meta,
            &name,
            OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_raw_mode(0o600),
        ) {
            Ok(fd) => return Ok((meta, File::from(fd), name)),
            Err(rustix::io::Errno::EXIST) => {}
            Err(error) => return Err(error.into()),
        }
    }
}

/// Where the store and the staged files are, below the base directory. A directory in the place
/// of the document file of older programs, which stop at it: see `docs/file-store.md`.
pub const STORE_DIR: &str = ".teamtypev/doc";
pub const STAGED_DIR: &str = ".teamtypev/doc/staged";

fn staged_name(name: u64) -> String {
    format!("{name:016x}")
}

fn open_staged_dir(base_dir: &Path) -> Result<OwnedFd> {
    Ok(open_beneath(
        base_dir,
        &base_dir.join(STAGED_DIR),
        OFlags::DIRECTORY | OFlags::RDONLY,
    )?
    .into())
}

/// Where a look at a shared file got.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Place {
    /// The file, or for a missing one the last directory on the way to it, is on another disk than
    /// the base directory.
    pub is_elsewhere: bool,
    /// When (ns) the file last changed in any way, or for a missing one the names in that directory.
    /// The same at two looks: nothing happened in between.
    pub changed_ns: i128,
}

/// What is at `path` now. `Look::Nothing` only if its directory, or the last one on the way to it,
/// was read and lacks it, below a base directory that is still the one that was pinned. Reads the
/// whole file.
pub fn look(base_dir: &Path, path: &Path) -> (Look, Place) {
    const N_TRIES: usize = 3;
    if look_point(base_dir).is_err() {
        return (Look::Unknown, Place::default());
    }
    // A file that is renamed at this very moment can be missing at one step and there at another.
    std::iter::repeat_with(|| look_once(base_dir, path))
        .take(N_TRIES)
        .find(|(look, _)| *look != Look::Unknown)
        .unwrap_or_default()
}

fn look_once(base_dir: &Path, path: &Path) -> (Look, Place) {
    let unknown = (Look::Unknown, Place::default());
    let Ok((mut dir, relative)) = open_base_and_relative(base_dir, path) else {
        return unknown;
    };
    let device = |dir: &File| dir.metadata().map(|metadata| metadata.dev()).ok();
    let base = File::from(match dir.try_clone() {
        Ok(base) => base,
        Err(_) => return unknown,
    });
    let base_device = device(&base);
    // Asked before the look for the name: a later change is seen at the next look.
    let missing_in = |dir: &OwnedFd| {
        let metadata = File::from(dir.try_clone().ok()?).metadata().ok()?;
        Some(Place {
            is_elsewhere: Some(metadata.dev()) != base_device,
            changed_ns: ns(metadata.mtime(), metadata.mtime_nsec()),
        })
    };
    let mut components: Vec<_> = relative.components().collect();
    let Some(name) = components.pop() else {
        return unknown;
    };
    for component in components {
        let component = component.as_os_str();
        let Some(place) = missing_in(&dir) else {
            return unknown;
        };
        match open_dir_nofollow(&dir, component) {
            Ok(next) => dir = next,
            Err(error) if is_not_found(&error) => return (Look::Nothing, place),
            Err(_) => {
                // A file took the place of the directory: what was below it is gone.
                return match rustix::fs::statat(&dir, component, AtFlags::SYMLINK_NOFOLLOW) {
                    Ok(stat) if is_regular(&stat) => (Look::Nothing, place),
                    _ => unknown,
                };
            }
        }
    }
    let Some(mut place) = missing_in(&dir) else {
        return unknown;
    };
    let (look, changed_ns) = look_at(&dir, name.as_os_str());
    if look != Look::Nothing {
        place.changed_ns = changed_ns;
    }
    (look, place)
}

fn ns(seconds: impl Into<i128>, ns: impl Into<i128>) -> i128 {
    seconds.into() * 1_000_000_000 + ns.into()
}

/// What the staged file has now; `Look::Unknown` if the directory of staged files is missing.
pub fn look_staged(base_dir: &Path, name: u64) -> Look {
    if look_point(base_dir).is_err() {
        return Look::Unknown;
    }
    open_staged_dir(base_dir).map_or(Look::Unknown, |dir| {
        look_at(&dir, OsStr::new(&staged_name(name))).0
    })
}

fn is_regular(stat: &rustix::fs::Stat) -> bool {
    rustix::fs::FileType::from_raw_mode(stat.st_mode) == rustix::fs::FileType::RegularFile
}

/// Tells a file from every other one, also from a later one that gets its inode number: made of
/// that number and the time when the file was made, where the file system knows it. The file that
/// `name` names in `dir`, or, with an empty name, the open file `dir`.
fn identity(dir: impl AsFd, name: &OsStr) -> Result<u64, rustix::io::Errno> {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    let (inode, made_ns) = {
        use rustix::fs::StatxFlags;
        let flags = AtFlags::SYMLINK_NOFOLLOW | AtFlags::EMPTY_PATH;
        let wanted = StatxFlags::INO | StatxFlags::BTIME;
        let stat = rustix::fs::statx(dir, name, flags, wanted)?;
        let made = stat.stx_btime;
        (
            stat.stx_ino,
            made.tv_sec.cast_unsigned().wrapping_mul(1_000_000_000) + u64::from(made.tv_nsec),
        )
    };
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    let (inode, made_ns) = {
        let stat = if name.is_empty() {
            rustix::fs::fstat(dir)?
        } else {
            rustix::fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW)?
        };
        #[cfg(target_vendor = "apple")]
        let made_ns =
            (stat.st_birthtime as u64).wrapping_mul(1_000_000_000) + stat.st_birthtime_nsec as u64;
        #[cfg(not(target_vendor = "apple"))]
        let made_ns = 0;
        (stat.st_ino as u64, made_ns)
    };
    Ok(inode.rotate_left(40) ^ made_ns)
}

/// What has this name, and when (ns) it last changed in any way.
fn look_at(dir: &OwnedFd, name: &OsStr) -> (Look, i128) {
    use rustix::io::Errno;
    // Not blocking: opening a named pipe would wait for a writer.
    let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
    let unknown = (Look::Unknown, 0);
    let strange = || {
        let id = identity(dir, name).ok()?;
        let stat = rustix::fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW).ok()?;
        Some((Look::Strange { id }, ns(stat.st_ctime, stat.st_ctime_nsec)))
    };
    match rustix::fs::openat(dir, name, flags, Mode::empty()) {
        Ok(fd) => {
            let mut file = File::from(fd);
            if !file.metadata().is_ok_and(|metadata| metadata.is_file()) {
                return strange().unwrap_or(unknown);
            }
            let mut bytes = Vec::new();
            if file.read_to_end(&mut bytes).is_ok()
                && let Ok(id) = identity(&file, OsStr::new(""))
                && let Ok(metadata) = file.metadata()
            {
                let changed_ns = ns(metadata.ctime(), metadata.ctime_nsec());
                (Look::File { id, bytes }, changed_ns)
            } else {
                unknown
            }
        }
        Err(Errno::NOENT) => (Look::Nothing, 0),
        Err(Errno::LOOP | Errno::ACCESS | Errno::PERM | Errno::NXIO) => {
            strange().unwrap_or(unknown)
        }
        Err(_) => unknown,
    }
}

/// Writes `content` as the staged file `name`, with the permissions of the file at `path`, or the
/// usual ones (0666 less the umask) if there is none. Returns its identity and the open file: the
/// bytes are on the disk itself once `sync_staged` was called for it, and its name is once
/// `sync_directory(STAGED_DIR)` was.
pub fn stage(base_dir: &Path, name: u64, content: &[u8], path: &Path) -> Result<(u64, File)> {
    io_point(base_dir)?;
    let staged = open_staged_dir(base_dir)?;
    let name = staged_name(name);
    let of_shared = (|| {
        let path = check_inside_base_dir_and_canonicalize(base_dir, path).ok()?;
        let (dir, place) = open_parent_beneath(base_dir, &path).ok()?;
        let stat = rustix::fs::statat(&dir, &place, AtFlags::SYMLINK_NOFOLLOW).ok()?;
        #[cfg_attr(not(target_vendor = "apple"), expect(clippy::useless_conversion))]
        let mode = u32::from(stat.st_mode);
        is_regular(&stat).then(|| fs::Permissions::from_mode(mode & 0o7777))
    })();
    let file: File = rustix::fs::openat(
        &staged,
        &name,
        OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        // Never more than what the shared file allows.
        Mode::from_raw_mode(if of_shared.is_some() { 0o600 } else { 0o666 }),
    )?
    .into();
    let written = (|| {
        mid_point(base_dir)?;
        (&file).write_all(content)?;
        if let Some(permissions) = of_shared {
            file.set_permissions(permissions)?;
        }
        mid_point(base_dir)?;
        Ok(identity(&file, OsStr::new(""))?)
    })();
    if written.is_err() && mid_point(base_dir).is_ok() {
        let _ = rustix::fs::unlinkat(&staged, &name, AtFlags::empty());
    }
    written.map(|id| (id, file))
}

/// Waits until the bytes of these staged files are on the disk itself: one `fsync` each, several at
/// once, which file systems write together. Removes them all if one fails: the system may say that
/// a second try works though the bytes are lost.
pub fn sync_staged(base_dir: &Path, files: &[(u64, File)]) -> Result<()> {
    const N_AT_ONCE: usize = 16;
    let synced = mid_point(base_dir).and_then(|()| {
        if let [(_, file)] = files {
            return Ok(file.sync_all()?);
        }
        std::thread::scope(|scope| {
            let mut threads = vec![];
            for files in files.chunks(files.len().div_ceil(N_AT_ONCE).max(1)) {
                threads
                    .push(scope.spawn(|| files.iter().try_for_each(|(_, file)| file.sync_all())));
            }
            for thread in threads {
                thread.join().expect("syncing does not panic")?;
            }
            Ok(())
        })
    });
    if synced.is_err()
        && mid_point(base_dir).is_ok()
        && let Ok(staged) = open_staged_dir(base_dir)
    {
        for (name, _) in files {
            let _ = rustix::fs::unlinkat(&staged, staged_name(*name), AtFlags::empty());
        }
    }
    synced
}

/// How `exchange_staged` moves files.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Move {
    /// The staged file and the one at the path change places.
    Exchange,
    /// The staged file goes where no file is.
    Create,
    /// The file at the path goes to the staged name, where no file is.
    Remove,
}

/// Moves the files in one step. `false`: it did not happen, because a file is missing or in the way.
/// After an error only a look at both names tells. On the disk itself once `sync_directory` was
/// called for both directories.
#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "redox"
))]
pub fn exchange_staged(base_dir: &Path, name: u64, path: &Path, how: Move) -> Result<bool> {
    use rustix::{
        fs::{RenameFlags, renameat_with},
        io::Errno,
    };
    io_point(base_dir)?;
    let path = check_inside_base_dir_and_canonicalize(base_dir, path)?;
    if how == Move::Create {
        create_dir_all(base_dir, path.parent().context("File has no parent")?)?;
    }
    let staged = open_staged_dir(base_dir)?;
    let name = staged_name(name);
    let (dir, place) = open_parent_beneath(base_dir, &path)?;
    mid_point(base_dir)?;
    let result = match how {
        Move::Exchange => renameat_with(&staged, &name, &dir, &place, RenameFlags::EXCHANGE),
        Move::Create => renameat_with(&staged, &name, &dir, &place, RenameFlags::NOREPLACE),
        Move::Remove => renameat_with(&dir, &place, &staged, &name, RenameFlags::NOREPLACE),
    };
    let moved = match result {
        Ok(()) => true,
        Err(Errno::NOENT | Errno::EXIST) => false,
        Err(error) => return Err(error.into()),
    };
    mid_point(base_dir)?;
    Ok(moved)
}

#[cfg(not(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "redox"
)))]
pub fn exchange_staged(_: &Path, _: u64, _: &Path, _: Move) -> Result<bool> {
    bail!("Atomic file exchange is unsupported on this platform")
}

/// Renames a file unless the new name is taken, which `false` says.
#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "redox"
))]
pub fn rename_to_free_name(base_dir: &Path, from: &Path, to: &Path) -> Result<bool> {
    io_point(base_dir)?;
    let (from_dir, from) = open_parent_beneath(base_dir, from)?;
    let (to_dir, to) = open_parent_beneath(base_dir, to)?;
    let flags = rustix::fs::RenameFlags::NOREPLACE;
    match rustix::fs::renameat_with(&from_dir, &from, &to_dir, &to, flags) {
        Ok(()) => Ok(true),
        Err(rustix::io::Errno::EXIST) => Ok(false),
        Err(error) => Err(error.into()),
    }
}

#[cfg(not(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "redox"
)))]
pub fn rename_to_free_name(_: &Path, _: &Path, _: &Path) -> Result<bool> {
    bail!("Renaming without replacing is unsupported on this platform")
}

/// Waits until the names in this directory are on the disk itself: file systems like Btrfs could
/// otherwise keep a later save and lose the exchange that it tells of. One `fsync`.
pub fn sync_directory(base_dir: &Path, path: &Path) -> Result<()> {
    io_point(base_dir)?;
    let dir = if path == base_dir {
        open_base_and_relative(base_dir, path)?.0.into()
    } else {
        open_beneath(
            base_dir,
            &check_inside_base_dir_and_canonicalize(base_dir, path)?,
            OFlags::DIRECTORY | OFlags::RDONLY,
        )?
    };
    Ok(dir.sync_all()?)
}

/// What changes whenever somebody writes to a file: inode number, size, and the times (in ns) of the
/// last change of its bytes and of anything.
pub type Stamp = (u64, u64, i128, i128);

/// The stamp of a staged file, without reading it.
pub fn stamp_of_staged(base_dir: &Path, name: u64) -> Option<Stamp> {
    let file = base_dir.join(STAGED_DIR).join(staged_name(name));
    let found = fs::symlink_metadata(file).ok()?;
    Some((
        found.ino(),
        found.size(),
        ns(found.mtime(), found.mtime_nsec()),
        ns(found.ctime(), found.ctime_nsec()),
    ))
}

/// Which of these staged files a program of this user has open to write, as far as the system tells:
/// on Linux, without files that are only mapped into memory; elsewhere none. Reads the list of open
/// files of every process, about 10 ms.
pub fn staged_open_to_write(base_dir: &Path, names: &[u64]) -> Vec<u64> {
    let ids: Vec<_> = names
        .iter()
        .filter_map(|name| {
            let found =
                fs::symlink_metadata(base_dir.join(STAGED_DIR).join(staged_name(*name))).ok()?;
            Some((found.dev(), found.ino(), *name))
        })
        .collect();
    let mut open = vec![];
    let processes = fs::read_dir("/proc").into_iter().flatten().flatten();
    for process in processes {
        // The tests' other programs are in this process, and there are many tests.
        let is_process = process.file_name().to_string_lossy().parse::<u32>();
        if !is_process.is_ok_and(|id| !cfg!(test) || id == std::process::id()) {
            continue;
        }
        let handles = fs::read_dir(process.path().join("fd"));
        for handle in handles.into_iter().flatten().flatten() {
            let handle = handle.path();
            // The permissions of the link are how the file was opened.
            if fs::symlink_metadata(&handle).is_ok_and(|link| link.mode() & 0o200 != 0)
                && let Ok(file) = fs::metadata(&handle)
            {
                #[cfg(test)]
                if fault::is_open_hidden(file.ino()) {
                    continue;
                }
                open.extend(
                    ids.iter()
                        .filter(|id| (id.0, id.1) == (file.dev(), file.ino()))
                        .map(|id| id.2),
                );
            }
        }
    }
    open
}

/// Removes the staged file; if its bytes cannot be read, it may be the only copy of something,
/// and is moved to `.teamtypev/lost-*` instead, which is returned.
pub fn drop_staged(base_dir: &Path, name: u64) -> Result<Option<PathBuf>> {
    let found = look_staged(base_dir, name);
    match found {
        Look::Nothing => Ok(None),
        Look::File { .. } => {
            io_point(base_dir)?;
            let dir = open_staged_dir(base_dir)?;
            rustix::fs::unlinkat(&dir, staged_name(name), AtFlags::empty())?;
            Ok(None)
        }
        Look::Strange { .. } => keep_staged(base_dir, name).map(Some),
        Look::Unknown => bail!("The staged file {name:x} could not be looked at"),
    }
}

/// Moves the staged file to `.teamtypev/lost-*`, where nothing looks at it again.
pub fn keep_staged(base_dir: &Path, name: u64) -> Result<PathBuf> {
    let staged = base_dir.join(STAGED_DIR).join(staged_name(name));
    let mut n = 0;
    loop {
        let lost = base_dir.join(format!(".teamtypev/lost-{}-{n}", staged_name(name)));
        if rename_to_free_name(base_dir, &staged, &lost)? {
            return Ok(lost);
        }
        n += 1;
    }
}

/// The names of the staged files.
pub fn staged_names(base_dir: &Path) -> Result<Vec<u64>> {
    let mut names = vec![];
    for entry in fs::read_dir(base_dir.join(STAGED_DIR))? {
        if let Some(name) = entry?.file_name().to_str()
            && let Ok(name) = u64::from_str_radix(name, 16)
        {
            names.push(name);
        }
    }
    Ok(names)
}

/// Tries on files of its own in `.teamtypev` what `exchange` and `put_back` need. Some file systems,
/// such as NFS, refuse it, and then nothing that others type could be saved here.
///
/// # Errors
///
/// When the file system refuses, or the files cannot be made.
pub fn check_can_exchange(absolute_base_dir: &Path) -> Result<()> {
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    ))]
    {
        use rustix::fs::{RenameFlags, renameat_with, unlinkat};
        let (meta, _, a) = create_in_metadata_dir(absolute_base_dir, ".tmp")?;
        let result = create_in_metadata_dir(absolute_base_dir, ".tmp").and_then(|(_, _, b)| {
            let renamed = renameat_with(&meta, &a, &meta, &b, RenameFlags::EXCHANGE)
                .and_then(|()| unlinkat(&meta, &b, AtFlags::empty()))
                .and_then(|()| renameat_with(&meta, &a, &meta, &b, RenameFlags::NOREPLACE));
            let _ = unlinkat(&meta, &b, AtFlags::empty());
            renamed.with_context(|| {
                format!(
                    "TeamTypeV cannot save files safely in '{}': the file system there cannot swap two files in one step. Network folders (NFS) often cannot. Use a directory on a local disk",
                    absolute_base_dir.display()
                )
            })
        });
        let _ = unlinkat(&meta, &a, AtFlags::empty());
        result?;
    }
    Ok(())
}

fn sidecar_of(staged: &OsStr) -> OsString {
    let mut name = staged.to_owned();
    name.push(".base");
    name
}

/// Fills the staged file and exchanges it with the file at `path`; the bytes that were there.
///
/// With `keep` (the prefix of the name the displaced file keeps, and the base to store next to
/// it), the staged file gets that name once it holds all its bytes: a process that dies between
/// creating and filling it leaves a neutral `.tmp` file, not an empty file that a restart takes
/// for the displaced text of a user.
fn exchange(
    absolute_base_dir: &Path,
    path: &Path,
    content: &[u8],
    mut file: File,
    (meta, staged): (&OwnedFd, &mut OsString),
    keep: Option<(&str, Option<&[u8]>)>,
    holds: &mut Staged,
) -> Result<Option<Vec<u8>>> {
    file.write_all(content)?;
    if let Some((prefix, base)) = keep {
        let unique = staged
            .to_str()
            .and_then(|name| name.strip_prefix(".tmp"))
            .context("A staged file with an unexpected name")?;
        let named = OsString::from(format!("{prefix}{unique}"));
        mid_point(absolute_base_dir)?;
        // The random part is unique enough that no other file has this name.
        rustix::fs::renameat(meta, &*staged, meta, &named)?;
        *staged = named;
        if let Some(base) = base {
            mid_point(absolute_base_dir)?;
            let fd = rustix::fs::openat(
                meta,
                sidecar_of(staged),
                OFlags::WRONLY
                    | OFlags::CREATE
                    | OFlags::TRUNC
                    | OFlags::NOFOLLOW
                    | OFlags::CLOEXEC,
                Mode::from_raw_mode(0o600),
            )?;
            File::from(fd).write_all(base)?;
        }
    }
    let staged = &*staged;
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
        match rustix::fs::renameat_with(
            meta,
            staged,
            &dir,
            &name,
            rustix::fs::RenameFlags::EXCHANGE,
        ) {
            Ok(()) => {
                *holds = Staged::Displaced;
                mid_point(absolute_base_dir)?;
                return read_no_follow(meta, staged).map(Some);
            }
            Err(rustix::io::Errno::NOENT) => {
                mid_point(absolute_base_dir)?;
                match rustix::fs::renameat_with(
                    meta,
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
        let _ = (dir, name, meta, staged, holds);
        Err(anyhow::anyhow!(
            "Atomic file exchange is unsupported on this platform"
        ))
    }
}

/// Reads a file the daemon moved into `.teamtypev`. What was moved may be a symbolic link that
/// another program put in the file's place; following it would read outside the base directory.
fn read_no_follow(dir: &OwnedFd, name: &OsStr) -> Result<Vec<u8>> {
    let fd = rustix::fs::openat(
        dir,
        name,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )?;
    let mut bytes = Vec::new();
    File::from(fd).read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// Removes a displaced file kept by `replace_file_keeping` and its stored base.
pub fn remove_displaced(absolute_base_dir: &Path, kept: &Path) {
    let Ok((dir, name)) = open_parent_beneath(absolute_base_dir, kept) else {
        return;
    };
    if mid_point(absolute_base_dir).is_ok() {
        let _ = rustix::fs::unlinkat(&dir, &name, AtFlags::empty());
    }
    if mid_point(absolute_base_dir).is_ok() {
        let _ = rustix::fs::unlinkat(&dir, sidecar_of(name.as_os_str()), AtFlags::empty());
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
    let (dir, name) = open_parent_beneath(absolute_base_dir, &path)?;
    // Kept until removed below: a process that dies half-way leaves what it had taken.
    let (meta, reserved, taken) =
        create_in_metadata_dir(absolute_base_dir, keep_prefix.unwrap_or(".removed"))?;
    drop(reserved);
    // Replaces the reserved empty file.
    let moved = mid_point(absolute_base_dir)
        .and_then(|()| Ok(rustix::fs::renameat(&dir, &name, &meta, &taken)?));
    if let Err(error) = moved {
        if mid_point(absolute_base_dir).is_ok() {
            let _ = rustix::fs::unlinkat(&meta, &taken, AtFlags::empty());
        }
        return Err(error);
    }
    match mid_point(absolute_base_dir).and_then(|()| read_no_follow(&meta, &taken)) {
        Ok(bytes) if keep_prefix.is_some() => Ok((
            bytes,
            Some(absolute_base_dir.join(".teamtypev").join(&taken)),
        )),
        Ok(bytes) => {
            // A leftover is clutter; the caller must still get the bytes.
            if mid_point(absolute_base_dir).is_ok() {
                let _ = rustix::fs::unlinkat(&meta, &taken, AtFlags::empty());
            }
            Ok((bytes, None))
        }
        Err(error) => {
            // Not a regular file we can read: put it back.
            if mid_point(absolute_base_dir).is_ok() {
                let _ = put_back((&meta, &taken), &dir, &name);
            }
            Err(error)
        }
    }
}

/// Moves what `remove_file_returning` took back to its name, unless a new file is there by now
/// (where the system can tell): that one is another program's and stays.
fn put_back(
    (from, taken): (&OwnedFd, &OsStr),
    dir: &OwnedFd,
    name: &Path,
) -> rustix::io::Result<()> {
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    ))]
    let result =
        rustix::fs::renameat_with(from, taken, dir, name, rustix::fs::RenameFlags::NOREPLACE);
    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    )))]
    let result = rustix::fs::renameat(from, taken, dir, name);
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
    let (from, taken_name) = open_parent_beneath(absolute_base_dir, taken)?;
    Ok(put_back((&from, taken_name.as_os_str()), &dir, &name)?)
}

pub fn create_dir(absolute_base_dir: &Path, absolute_dir_path: &Path) -> Result<()> {
    io_point(absolute_base_dir)?;
    let canonical_dir_path =
        check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_dir_path)?;
    let (dir, name) = open_parent_beneath(absolute_base_dir, &canonical_dir_path)?;
    match rustix::fs::mkdirat(&dir, &name, Mode::from_raw_mode(0o700)) {
        Ok(()) => {
            // Opened without following a symbolic link: one swapped in since is not changed.
            let created = open_dir_nofollow(&dir, name.as_os_str())?;
            rustix::fs::fchmod(&created, Mode::from_raw_mode(0o700))?;
        }
        // Also an error when what is there is not a directory (or is a symbolic link).
        Err(rustix::io::Errno::EXIST) => drop(open_dir_nofollow(&dir, name.as_os_str())?),
        Err(error) => return Err(error.into()),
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

/// Which directory a path names: the same again only while the path still leads to that
/// directory, and not to one that was put in its place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirectoryId {
    device: u64,
    inode: u64,
}

/// Base directories whose path must keep naming the directory it named when pinned.
static PINNED_BASE_DIRS: std::sync::Mutex<Vec<(PathBuf, DirectoryId)>> =
    std::sync::Mutex::new(Vec::new());

/// From now on, every read and write in `base_dir` fails if the path names another directory
/// than now (it was moved away and another put in its place), instead of landing in that other
/// directory. The daemon checks the same between messages, but a message handled while the
/// directory is replaced would otherwise still write into the new one. Returns the directory.
pub fn pin_base_dir(base_dir: &Path) -> Option<DirectoryId> {
    let id = directory_id(base_dir)?;
    let mut pinned = pinned_base_dirs();
    pinned.retain(|(path, _)| path != base_dir);
    pinned.push((base_dir.to_path_buf(), id));
    drop(pinned);
    Some(id)
}

fn pinned_base_dirs() -> std::sync::MutexGuard<'static, Vec<(PathBuf, DirectoryId)>> {
    PINNED_BASE_DIRS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn check_pinned(base_dir: &Path, dir: &OwnedFd) -> Result<()> {
    let Some(id) = pinned_base_dirs()
        .iter()
        .find(|(path, _)| path == base_dir)
        .map(|(_, id)| *id)
    else {
        return Ok(());
    };
    let stat = rustix::fs::fstat(dir)?;
    let now = DirectoryId {
        device: stat.st_dev as u64,
        inode: stat.st_ino as u64,
    };
    if now != id {
        return Err(BaseReplaced(base_dir.to_path_buf()).into());
    }
    Ok(())
}

/// A pinned base directory's path names another directory than when it was pinned.
#[derive(Debug)]
pub struct BaseReplaced(PathBuf);

impl std::fmt::Display for BaseReplaced {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "'{}' is no longer the directory TeamTypeV was started in",
            self.0.display()
        )
    }
}

impl std::error::Error for BaseReplaced {}

/// The directory that `path` names now, if it names one.
#[must_use]
pub fn directory_id(path: &Path) -> Option<DirectoryId> {
    use std::os::unix::fs::MetadataExt;

    let metadata = fs::metadata(path).ok()?;
    metadata.is_dir().then(|| DirectoryId {
        device: metadata.dev(),
        inode: metadata.ino(),
    })
}

pub fn exists(absolute_base_dir: &Path, absolute_file_path: &Path) -> Result<bool> {
    look_point(absolute_base_dir)?;
    let canonical_file_path =
        check_inside_base_dir_and_canonicalize(absolute_base_dir, absolute_file_path)?;
    if canonical_file_path == absolute_and_canonicalized(absolute_base_dir)? {
        return Ok(canonical_file_path.exists());
    }
    // Like `Path::exists`, any failure to look means "no". The look starts at the base directory
    // and follows no symbolic link: one swapped in after the check is not looked through. A
    // symbolic link still there after canonicalization points nowhere (it would have been
    // resolved otherwise), which `Path::exists` also calls missing. A replaced base directory is
    // an error, not "missing": callers would otherwise treat its files as deleted.
    let (dir, name) = match open_parent_beneath(absolute_base_dir, &canonical_file_path) {
        Ok(found) => found,
        Err(e) if e.is::<BaseReplaced>() => return Err(e),
        Err(_) => return Ok(false),
    };
    Ok(
        rustix::fs::statat(&dir, &name, AtFlags::SYMLINK_NOFOLLOW).is_ok_and(|stat| {
            rustix::fs::FileType::from_raw_mode(stat.st_mode) != rustix::fs::FileType::Symlink
        }),
    )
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

    // A file that Git tracks must reach the peers, or their Git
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

/// Whether a folder, not a link to one, is at this path in the shared directory.
#[must_use]
pub fn is_dir(absolute_base_dir: &Path, absolute_path: &Path) -> bool {
    open_parent_beneath(absolute_base_dir, absolute_path).is_ok_and(|(dir, name)| {
        rustix::fs::statat(&dir, &name, AtFlags::SYMLINK_NOFOLLOW).is_ok_and(|stat| {
            rustix::fs::FileType::from_raw_mode(stat.st_mode) == rustix::fs::FileType::Directory
        })
    })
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
    check_pinned(base_dir, &dir)?;
    Ok((dir, relative))
}

fn open_dir_nofollow(dir: &OwnedFd, name: &OsStr) -> Result<OwnedFd> {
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
    /// A write that runs while the base directory is replaced fails instead of putting the file
    /// (or `.teamtypev`) into the directory now at that path.
    #[test]
    fn nothing_is_written_into_a_directory_put_in_place_of_a_pinned_base() {
        let root = tempdir().unwrap();
        let base = root.path().join("p");
        fs::create_dir(&base).unwrap();
        assert!(pin_base_dir(&base).is_some());
        replace_file(&base, &base.join("a.txt"), b"before").unwrap();
        fs::rename(&base, root.path().join("m")).unwrap();
        fs::create_dir(&base).unwrap();
        assert!(replace_file(&base, &base.join("a.txt"), b"after").is_err());
        assert!(create_dir(&base, &base.join("d")).is_err());
        assert!(exists(&base, &base.join("a.txt")).is_err());
        assert_eq!(fs::read_dir(&base).unwrap().count(), 0);
        assert_eq!(fs::read(root.path().join("m/a.txt")).unwrap(), b"before");
    }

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
        if fs::write(project_dir.join(OsStr::from_bytes(b"caf\xe9.txt")), b"y").is_err() {
            return;
        }
        let odd_dir = project_dir.join(OsStr::from_bytes(b"d\xffir"));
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
    use std::os::unix::fs::symlink;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    #[test]
    fn checking_for_exchange_passes_on_a_local_disk_and_leaves_no_files() {
        let dir = tempfile::tempdir().unwrap();
        check_can_exchange(dir.path()).unwrap();
        let left = fs::read_dir(dir.path().join(".teamtypev")).unwrap().count();
        assert_eq!(left, 0);
    }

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
        symlink(&outside, base.join("s")).unwrap();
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
                        symlink(&target, &file).unwrap();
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

    /// Another program swaps `.teamtypev` for a symbolic link to a directory outside the base
    /// directory at any point of a replacement or removal. Nothing the daemon stages, keeps or
    /// takes may land outside.
    #[test]
    fn nothing_is_staged_outside_when_the_metadata_directory_is_swapped() {
        for (replacing, keep) in [(true, false), (true, true), (false, false), (false, true)] {
            for after in 0..40 {
                let dir = tempfile::tempdir().unwrap();
                let base = dir.path().join("project");
                let outside = dir.path().join("outside");
                fs::create_dir_all(base.join(".teamtypev")).unwrap();
                fs::create_dir(&outside).unwrap();
                fs::write(base.join("a"), b"inside").unwrap();
                let (meta, moved, target) = (
                    base.join(".teamtypev"),
                    base.join(".moved"),
                    outside.clone(),
                );
                fault::arm_at_any_point(
                    &base,
                    after,
                    fault::Action::Outside(Box::new(move || {
                        fs::rename(&meta, &moved).unwrap();
                        symlink(&target, &meta).unwrap();
                    })),
                );
                let prefix = keep.then_some("displaced-");
                let _ = if replacing {
                    replace_file_keeping(&base, &base.join("a"), b"new", prefix, Some(b"old"))
                        .map(|_| ())
                } else {
                    remove_file_returning(&base, &base.join("a"), prefix).map(|_| ())
                };
                fault::disarm();
                let leaked: Vec<_> = fs::read_dir(&outside).unwrap().collect();
                assert!(
                    leaked.is_empty(),
                    "replacing {replacing}, keep {keep}, swapped at point {after}: {leaked:?}"
                );
            }
        }
    }

    /// Two directories inside and outside, swapped with each other over and over by another
    /// program; returns the base directory, the swapped name inside, and the outside directory.
    fn swapping_dirs(
        dir: &Path,
    ) -> (
        PathBuf,
        PathBuf,
        PathBuf,
        Arc<AtomicBool>,
        std::thread::JoinHandle<()>,
    ) {
        let base = dir.join("project");
        let outside = dir.join("outside");
        fs::create_dir_all(base.join("d")).unwrap();
        fs::create_dir(&outside).unwrap();
        symlink(&outside, base.join("s")).unwrap();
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
        let d = base.join("d");
        (base, d, outside, stop, adversary)
    }

    /// `exists` does not tell whether a file outside the base directory exists, when a checked
    /// directory is swapped for a symbolic link between the check and the look.
    #[test]
    fn exists_does_not_look_outside_when_a_dir_is_swapped_for_symlink() {
        let dir = tempfile::tempdir().unwrap();
        let (base, d, outside, stop, adversary) = swapping_dirs(dir.path());
        fs::write(outside.join("x"), b"SECRET").unwrap();
        let mut escaped = false;
        for _ in 0..20_000 {
            if exists(&base, &d.join("x")).unwrap_or(false) {
                escaped = true;
                break;
            }
        }
        stop.store(true, Ordering::Relaxed);
        adversary.join().unwrap();
        assert!(!escaped, "escaped: saw a file outside the base directory");
    }

    /// `create_dir` creates nothing outside the base directory, and changes the permissions of
    /// nothing there, when a checked directory is swapped for a symbolic link.
    #[test]
    fn create_dir_does_not_escape_when_a_dir_is_swapped_for_symlink() {
        let dir = tempfile::tempdir().unwrap();
        let (base, d, outside, stop, adversary) = swapping_dirs(dir.path());
        for i in 0..5_000 {
            let _ = create_dir(&base, &d.join(format!("n{i}")));
        }
        stop.store(true, Ordering::Relaxed);
        adversary.join().unwrap();
        let leaked: Vec<_> = fs::read_dir(&outside).unwrap().collect();
        assert!(leaked.is_empty(), "escaped: created {leaked:?}");
    }

    /// The fd-relative `exists` and `create_dir` keep the meaning of the path-based ones.
    #[test]
    fn exists_and_create_dir_keep_their_meaning() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let base = dir.path().join("project");
        fs::create_dir(&base)?;
        fs::write(base.join("f"), b"x")?;
        symlink(base.join("f"), base.join("to_f"))?;
        symlink(base.join("none"), base.join("dangling"))?;
        assert!(exists(&base, &base)?);
        assert!(exists(&base, &base.join("f"))?);
        assert!(exists(&base, &base.join("to_f"))?);
        assert!(!exists(&base, &base.join("dangling"))?);
        assert!(!exists(&base, &base.join("none"))?);
        assert!(!exists(&base, &base.join("none/deeper"))?);
        assert!(!exists(&base, &base.join("f/deeper"))?);
        create_dir(&base, &base.join("c"))?;
        let mode = fs::metadata(base.join("c"))?.permissions().mode() & 0o777;
        assert_eq!(mode, 0o700);
        create_dir(&base, &base.join("c"))?;
        assert!(create_dir(&base, &base.join("f")).is_err());
        assert!(create_dir(&base, &base.join("dangling")).is_err());
        assert!(!base.join("none").exists());
        Ok(())
    }
}

#[cfg(test)]
mod walk_contract_tests {
    use super::*;

    /// The trusted contract of the `ignore` walk used by the proof: it yields only paths below
    /// the base directory, built from directory entry names, and never descends into a symlink.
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
