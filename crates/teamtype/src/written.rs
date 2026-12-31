// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Who touched the files that this program wrote: Linux tells at once of each file that is opened,
//! changed or closed (`inotify`), whoever does it, this program included. So one that nobody opened
//! has what was written, unread. Who has one open now it does not tell: messages come late or not at all.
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

    /// The watcher of the shared directory needs watches too, and a user has not many.
    const MAX_FILES: usize = 100;

    #[derive(Debug)]
    struct File {
        watch: i32,
        /// Until it is opened or changed.
        content: Option<Vec<u8>>,
    }

    /// The files that this program wrote last.
    #[derive(Debug, Default)]
    pub struct Written {
        events: Option<OwnedFd>,
        /// By their identity.
        files: HashMap<u64, File>,
    }

    impl Written {
        /// `staged` has the content, and nobody knows its name yet.
        pub fn add(&mut self, id: u64, staged: &Path, content: &[u8]) {
            if crate::sandbox::is_on_local_disk(staged) {
                self.update();
                // Then it counts as read.
                let _ = self.watch(id, staged, content);
            }
        }

        fn watch(&mut self, id: u64, staged: &Path, content: &[u8]) -> rustix::io::Result<()> {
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
            let flags = WatchFlags::OPEN | WatchFlags::MODIFY | WatchFlags::DONT_FOLLOW;
            let file = File {
                watch: inotify::add_watch(events, staged, flags)?,
                content: Some(content.to_vec()),
            };
            self.files.insert(id, file);
            Ok(())
        }

        /// What the file has, if nobody opened it until now.
        pub fn content(&mut self, id: u64) -> Option<&Vec<u8>> {
            self.update();
            self.files.get(&id)?.content.as_ref()
        }

        /// Takes in what Linux tells, and frees what is not needed any more.
        fn update(&mut self) {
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
                            // Not watched any more.
                            continue;
                        };
                        let what = event.events();
                        if what.contains(ReadFlags::IGNORED) {
                            // It is deleted.
                            self.files.remove(&id);
                            continue;
                        }
                        file.content = None;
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
        fn a_file_that_nobody_opened() {
            let dir = tempfile::tempdir().expect("a directory");
            let (staged, place) = (dir.path().join("staged"), dir.path().join("file"));
            fs::write(&staged, "text").expect("written");
            let mut written = Written::default();
            written.add(1, &staged, b"text");
            fs::rename(&staged, &place).expect("moved");
            assert_eq!(written.content(1), Some(&b"text".to_vec()));
            assert_eq!(written.content(2), None, "not known");
            fs::File::open(&place).expect("there");
            assert_eq!(written.content(1), None);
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
        pub const fn add(&mut self, _: u64, _: &Path, _: &[u8]) {}

        pub const fn content(&mut self, _: u64) -> Option<&Vec<u8>> {
            None
        }
    }
}
