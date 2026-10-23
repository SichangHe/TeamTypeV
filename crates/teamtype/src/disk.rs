// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Tracks the disk version separately from the shared text, which may contain unsaved typing.

use operational_transform::OperationSeq;
use std::time::{Duration, Instant};

use crate::types::TextDelta;

const SAVE_TIMEOUT: Duration = Duration::from_secs(30);

pub struct DiskText {
    pub content: String,
    saving_since: Option<Instant>,
}

impl DiskText {
    pub fn new(content: String) -> Self {
        Self {
            content,
            saving_since: None,
        }
    }

    /// The editor waits for acknowledgment before writing. Failed saves expire.
    pub fn saving(&mut self) {
        self.saving_since = Some(Instant::now());
    }

    pub fn is_saving(&self) -> bool {
        self.saving_since
            .is_some_and(|start| start.elapsed() < SAVE_TIMEOUT)
    }

    /// Records a completed save even if an outside writer replaced it before the next read.
    pub fn saved(&mut self, content: &str) {
        if self.saving_since.take().is_some() {
            content.clone_into(&mut self.content);
        }
    }

    /// Transforms an outside edit from the last disk version onto the shared version.
    pub fn changed(&mut self, disk: String, shared: &str) -> Option<TextDelta> {
        if self.is_saving() {
            return None;
        }
        if self.content == disk {
            return None;
        }
        if disk == shared {
            self.content = disk;
            return None;
        }
        let outside: TextDelta = dissimilar::diff(&self.content, &disk).into();
        let typing: TextDelta = dissimilar::diff(&self.content, shared).into();
        let outside: OperationSeq = outside.into();
        let typing: OperationSeq = typing.into();
        let (_, merged) = typing
            .transform(&outside)
            .expect("Diffs from the same disk text have the same base length");
        self.content = disk;
        Some(merged.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn outside_edit_preserves_unsaved_typing() {
        let mut disk = DiskText::new("old\n".into());
        let delta = disk
            .changed("pulled\n".into(), "old\ntyped 🦀\n")
            .expect("Outside edit");
        let op: OperationSeq = delta.into();
        assert_eq!(
            op.apply("old\ntyped 🦀\n").expect("Valid delta"),
            "pulled\ntyped 🦀\n"
        );
    }

    #[test]
    fn delayed_save_is_not_an_edit_and_checkout_can_restore_old_text() {
        let mut disk = DiskText::new("old\n".into());
        disk.saving();
        assert!(
            disk.changed("saved\n".into(), "saved\nnew typing\n")
                .is_none()
        );
        disk.saved("saved\n");
        let delta = disk
            .changed("old\n".into(), "saved\nnew typing\n")
            .expect("Checkout of a previous version is an outside edit");
        let op: OperationSeq = delta.into();
        assert_eq!(
            op.apply("saved\nnew typing\n").expect("Valid delta"),
            "old\nnew typing\n"
        );
    }

    #[test]
    fn save_completion_precedes_an_outside_write_without_replaying_the_save() {
        let mut disk = DiskText::new("old\n".into());
        disk.saving();
        disk.saved("saved\n");
        let delta = disk
            .changed("saved\noutside\n".into(), "saved\ntyping\n")
            .expect("Outside edit after the save");
        let op: OperationSeq = delta.into();
        let merged = op.apply("saved\ntyping\n").expect("Valid delta");
        assert_eq!(merged.matches("saved").count(), 1);
        assert!(merged.contains("outside\n"));
        assert!(merged.contains("typing\n"));
    }

    #[test]
    fn canceled_save_expires_and_actual_saved_bytes_may_differ_from_the_buffer() {
        let mut disk = DiskText::new("old\n".into());
        disk.saving();
        assert!(
            disk.changed("partial save".into(), "old\ntyping\n")
                .is_none()
        );
        disk.saved("formatted\n");
        assert!(
            disk.changed("formatted\n".into(), "formatted\ntyping\n")
                .is_none()
        );
        disk.saving_since = Instant::now().checked_sub(SAVE_TIMEOUT);
        assert!(
            disk.changed("outside\n".into(), "formatted\ntyping\n")
                .is_some()
        );
    }
}
