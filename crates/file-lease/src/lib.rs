// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Whether anybody has a file open to write, as the kernel knows it.
//!
//! Counting the messages of `inotify` does not tell: 2 programs that open it at once can look like 1,
//! and a close comes late while another program lists open files.

use std::fs::File;

/// Whether nobody at all has this file open or mapped to write now, not even this program.
///
/// `None`: the system does not tell, such as for a file of another user. Only for files on disks of this
/// computer: others write to a network disk unseen. `file` must be open to read only.
#[cfg(any(target_os = "linux", target_os = "android"))]
#[must_use]
pub fn nobody_writes(file: &File) -> Option<bool> {
    use std::io::{Error, ErrorKind};
    use std::os::fd::AsRawFd;

    /// Of `linux/fcntl.h`; `libc` has it only for musl.
    const F_SETSIG: libc::c_int = 10;

    let set = |command, value: libc::c_int| {
        // SAFETY: `file` is open during the call, and these commands take a number, no pointer.
        match unsafe { libc::fcntl(file.as_raw_fd(), command, value) } {
            -1 => Err(Error::last_os_error()),
            _ => Ok(()),
        }
    };
    // Whoever opens the file to write during the lease waits for its end, and this program gets a
    // signal: by default `SIGIO`, which would kill it. `SIGURG` does nothing.
    set(F_SETSIG, libc::SIGURG).ok()?;
    // A read lease is given only if nobody has the file open to write.
    match set(libc::F_SETLEASE, libc::F_RDLCK) {
        Ok(()) => {
            // At once, and not only as `file` closes: another program that lists open files can
            // delay that.
            let _ = set(libc::F_SETLEASE, libc::F_UNLCK);
            Some(true)
        }
        Err(error) if error.kind() == ErrorKind::WouldBlock => Some(false),
        Err(_) => None,
    }
}

/// The system does not tell.
#[cfg(not(any(target_os = "linux", target_os = "android")))]
#[must_use]
pub const fn nobody_writes(_: &File) -> Option<bool> {
    None
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use std::io::Write;
    use std::process::{Command, Stdio};
    use std::thread;

    use super::*;

    #[test]
    #[expect(clippy::disallowed_methods, reason = "`exec.rs` is in another crate")]
    fn tells_who_writes() {
        let dir = tempfile::tempdir().expect("a directory");
        let path = dir.path().join("file");
        let ask = || nobody_writes(&File::open(&path).expect("there"));
        let mut own = File::create(&path).expect("made");
        assert_eq!(ask(), Some(false));
        own.write_all(b"text").expect("written");
        drop(own);
        let _reader = File::open(&path).expect("there");
        assert_eq!(ask(), Some(true), "a reader does not count");
        let handle = File::options().append(true).open(&path).expect("there");
        let mut other = Command::new("sleep")
            .arg("60")
            .stdout(Stdio::from(handle))
            .spawn()
            .expect("runs");
        assert_eq!(ask(), Some(false), "another program");
        other.kill().expect("killed");
        other.wait().expect("ended");
        assert_eq!(ask(), Some(true));
    }

    /// A lease that meets another one's `open` must neither kill this program nor refuse the other.
    #[test]
    fn does_not_disturb_others() {
        let dir = tempfile::tempdir().expect("a directory");
        let path = dir.path().join("file");
        File::create(&path).expect("made");
        thread::scope(|scope| {
            let writer = scope.spawn(|| {
                for _ in 0..50_000 {
                    File::options().append(true).open(&path).expect("open");
                }
            });
            while !writer.is_finished() {
                let _ = nobody_writes(&File::open(&path).expect("there"));
            }
            writer.join().expect("no refusal");
        });
    }
}
