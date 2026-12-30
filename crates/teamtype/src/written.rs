// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Who touched the files that this program wrote: Linux tells at once of each file that is opened,
//! changed or closed (`inotify`), whoever does it, this program included. So one that nobody opened
//! has what was written, unread, and nobody can write to one that all who opened it closed again, once
//! it is out of its place.
//!
//! Only on file systems of this computer: another one's programs open files unseen.

#[cfg(any(target_os = "linux", target_os = "android"))]
pub use linux::Written;
#[cfg(not(any(target_os = "linux", target_os = "android")))]
pub use others::Written;

#[cfg(any(target_os = "linux", target_os = "android"))]
mod linux {
    use std::collections::HashMap;
    use std::mem::MaybeUninit;
    use std::os::fd::OwnedFd;
    use std::path::Path;

    use rustix::fs::inotify::{self, CreateFlags, ReadFlags, WatchFlags};

    /// ext2 to ext4, Btrfs, XFS, F2FS, ZFS, bcachefs, tmpfs.
    const LOCAL: [u64; 7] = [
        0xEF53,
        0x9123_683E,
        0x5846_5342,
        0xF2F5_2010,
        0x2FC1_2FC1,
        0xCA45_1A4E,
        0x0102_1994,
    ];
    /// The watcher of the shared directory needs watches too, and a user has not many.
    const MAX_FILES: usize = 100;

    #[derive(Debug)]
    struct File {
        watch: i32,
        /// Until it is opened or changed.
        content: Option<Vec<u8>>,
        n_open: i64,
    }

    /// The files that this program wrote last.
    #[derive(Debug, Default)]
    pub struct Written {
        events: Option<OwnedFd>,
        /// By their identity.
        files: HashMap<u64, File>,
    }

    impl Written {
        /// `staged` has the content, nobody knows its name yet, and it goes to `place`.
        pub fn add(&mut self, id: u64, staged: &Path, place: &Path, content: &[u8]) {
            let is_local = rustix::fs::statfs(staged)
                .is_ok_and(|system| LOCAL.contains(&u64::try_from(system.f_type).unwrap_or(0)));
            if is_local {
                self.update();
                // Then it counts as open.
                let _ = self.watch(id, staged, place, content);
            }
        }

        fn watch(
            &mut self,
            id: u64,
            staged: &Path,
            place: &Path,
            content: &[u8],
        ) -> rustix::io::Result<()> {
            if self.events.is_none() {
                self.events = Some(inotify::init(CreateFlags::NONBLOCK | CreateFlags::CLOEXEC)?);
            }
            let Some(events) = &self.events else {
                return Ok(());
            };
            // Linux counts the watches up.
            let oldest = self.files.iter().min_by_key(|(_, file)| file.watch);
            if self.files.len() >= MAX_FILES
                && let Some((&id, _)) = oldest
                && let Some(file) = self.files.remove(&id)
            {
                let _ = inotify::remove_watch(events, file.watch);
            }
            let flags = WatchFlags::OPEN | WatchFlags::CLOSE_WRITE | WatchFlags::CLOSE_NOWRITE;
            // Linux makes the same event twice in a row into 1, so 2 programs that open the file would
            // look like 1. With its directory watched too, each time gives 2 different ones.
            for directory in [staged, place].map(Path::parent).into_iter().flatten() {
                inotify::add_watch(events, directory, flags)?;
            }
            let flags = flags | WatchFlags::MODIFY | WatchFlags::DONT_FOLLOW;
            let file = File {
                watch: inotify::add_watch(events, staged, flags)?,
                content: Some(content.to_vec()),
                n_open: 0,
            };
            self.files.insert(id, file);
            Ok(())
        }

        /// What the file has, if nobody opened it until now.
        pub fn content(&mut self, id: u64) -> Option<&Vec<u8>> {
            self.update();
            self.files.get(&id)?.content.as_ref()
        }

        /// Whether surely nobody has it open. As of the last `update`.
        pub fn is_closed(&self, id: u64) -> bool {
            self.files.get(&id).is_some_and(|file| file.n_open <= 0)
        }

        /// Takes in what Linux tells, and frees what is not needed any more.
        pub fn update(&mut self) {
            let Some(events) = &self.events else {
                return;
            };
            let mut buffer = [MaybeUninit::uninit(); 4096];
            let mut reader = inotify::Reader::new(events, &mut buffer);
            loop {
                match reader.next() {
                    Ok(event) if event.events().contains(ReadFlags::QUEUE_OVERFLOW) => break,
                    Ok(event) => {
                        let mut files = self.files.iter_mut();
                        let found = files.find(|(_, file)| file.watch == event.wd());
                        let Some((&id, file)) = found else {
                            // Of a directory.
                            continue;
                        };
                        let what = event.events();
                        if what.contains(ReadFlags::IGNORED) {
                            // It is deleted.
                            self.files.remove(&id);
                            continue;
                        }
                        file.content = None;
                        if what.contains(ReadFlags::OPEN) {
                            file.n_open += 1;
                        } else if what.intersects(ReadFlags::CLOSE_WRITE | ReadFlags::CLOSE_NOWRITE)
                        {
                            file.n_open -= 1;
                        }
                    }
                    Err(rustix::io::Errno::INTR) => {}
                    Err(rustix::io::Errno::AGAIN) => return,
                    Err(_) => break,
                }
            }
            // Something was missed. The watches end with the handle.
            *self = Self::default();
        }
    }

    #[cfg(test)]
    mod tests {
        use std::fs;

        use super::*;

        #[test]
        fn who_has_a_file_open() {
            let dir = tempfile::tempdir().expect("a directory");
            let (staged, place) = (dir.path().join("staged/1"), dir.path().join("file"));
            fs::create_dir(dir.path().join("staged")).expect("made");
            fs::write(&staged, "text").expect("written");
            let mut written = Written::default();
            written.add(1, &staged, &place, b"text");
            fs::rename(&staged, &place).expect("moved");
            assert_eq!(written.content(1), Some(&b"text".to_vec()));
            assert!(written.is_closed(1));
            let open = || fs::File::open(&place).expect("there");
            let mut handles = vec![open(), open(), open()];
            let last = handles.pop();
            drop(handles);
            written.update();
            assert!(!written.is_closed(1), "1 of 3 is left");
            fs::rename(&place, &staged).expect("moved");
            drop(last);
            assert_eq!(written.content(1), None);
            assert!(written.is_closed(1));
            assert!(!written.is_closed(2), "not known");
        }
    }
}

#[cfg(not(any(target_os = "linux", target_os = "android")))]
mod others {
    use std::path::Path;

    /// The system does not tell.
    #[derive(Debug, Default)]
    pub struct Written {}

    #[expect(
        clippy::unused_self,
        clippy::needless_pass_by_ref_mut,
        reason = "the same as on Linux"
    )]
    impl Written {
        pub const fn add(&mut self, _: u64, _: &Path, _: &Path, _: &[u8]) {}

        pub const fn content(&mut self, _: u64) -> Option<&Vec<u8>> {
            None
        }

        pub const fn is_closed(&self, _: u64) -> bool {
            false
        }

        pub const fn update(&mut self) {}
    }
}
