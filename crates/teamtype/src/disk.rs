// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Tracks the disk version separately from the shared text, which may contain unsaved typing.

use operational_transform::OperationSeq;
use std::time::{Duration, Instant};

use crate::types::TextDelta;

const SAVE_TIMEOUT: Duration = Duration::from_secs(30);

pub fn stamp(path: &std::path::Path) -> Option<(std::time::SystemTime, u64)> {
    let metadata = std::fs::metadata(path).ok()?;
    Some((metadata.modified().ok()?, metadata.len()))
}

/// Bounds diff work on large rewrites by replacing their differing middle.
fn diff(before: &str, after: &str) -> TextDelta {
    if before.len().max(after.len()) <= 64 * 1024 {
        return dissimilar::diff(before, after).into();
    }
    let prefix = before
        .chars()
        .zip(after.chars())
        .take_while(|(a, b)| a == b)
        .count();
    let before: Vec<_> = before.chars().collect();
    let after: Vec<_> = after.chars().collect();
    let suffix = before[prefix..]
        .iter()
        .rev()
        .zip(after[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let mut delta = TextDelta::default();
    delta.retain(prefix);
    delta.delete(before.len() - prefix - suffix);
    delta.insert(
        &after[prefix..after.len() - suffix]
            .iter()
            .collect::<String>(),
    );
    delta.retain(suffix);
    delta
}

pub struct DiskText {
    pub content: String,
    saving_since: Vec<(usize, Instant)>,
    pub stamp: Option<(std::time::SystemTime, u64)>,
    pending: Option<Instant>,
    pub blocked: bool,
}

impl DiskText {
    pub fn new(content: String) -> Self {
        Self {
            content,
            saving_since: Vec::new(),
            stamp: None,
            pending: None,
            blocked: false,
        }
    }

    /// The editor waits for acknowledgment before writing. Failed saves expire.
    pub fn saving(&mut self, editor: usize) {
        self.saving_since
            .retain(|(_, start)| start.elapsed() < SAVE_TIMEOUT);
        self.saving_since.push((editor, Instant::now()));
    }

    pub fn is_saving(&self) -> bool {
        self.saving_since
            .iter()
            .any(|(_, start)| start.elapsed() < SAVE_TIMEOUT)
    }

    /// Records a completed save even if an outside writer replaced it before the next read.
    pub fn saved(&mut self, editor: usize, content: &str) {
        self.aborted(editor);
        content.clone_into(&mut self.content);
    }

    pub fn aborted(&mut self, editor: usize) {
        if let Some(index) = self.saving_since.iter().position(|(id, _)| *id == editor) {
            self.saving_since.remove(index);
        }
    }

    /// A changed file must keep the same metadata for a quiet interval before reading.
    pub fn ready(&mut self, stamp: Option<(std::time::SystemTime, u64)>) -> bool {
        if stamp.is_none() {
            self.stamp = None;
            self.unavailable();
            return false;
        }
        if stamp != self.stamp {
            self.stamp = stamp;
            self.pending = Some(Instant::now());
            self.blocked = true;
            return false;
        }
        let ready = self
            .pending
            .is_some_and(|start| start.elapsed() >= Duration::from_millis(300));
        if ready {
            self.saving_since.clear();
        }
        ready
    }

    pub fn observed(&mut self) {
        self.pending = None;
        self.blocked = false;
    }

    pub fn unavailable(&mut self) {
        self.pending = None;
        self.blocked = true;
    }

    pub fn settling(&self) -> bool {
        self.pending.is_some()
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
        let outside = diff(&self.content, &disk);
        let typing = diff(&self.content, shared);
        let outside: OperationSeq = outside.into();
        let typing: OperationSeq = typing.into();
        let Ok((_, merged)) = typing.transform(&outside) else {
            tracing::warn!("Unable to transform an outside disk edit");
            self.unavailable();
            return None;
        };
        self.content = disk;
        Some(merged.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aborted_save_preserves_baseline_and_other_editors_pending_save() {
        let mut disk = DiskText::new("old".into());
        disk.saving(1);
        disk.saving(2);
        disk.aborted(1);
        assert!(disk.is_saving());
        assert_eq!(disk.content, "old");
        disk.aborted(2);
        assert!(!disk.is_saving());
        assert!(disk.changed("outside".into(), "old typing").is_some());
    }

    #[test]
    fn overlapping_saves_stay_paused_until_both_complete() {
        let mut disk = DiskText::new("old".into());
        disk.saving(1);
        disk.saving(1);
        disk.saved(1, "first");
        assert!(disk.is_saving());
        assert!(disk.changed("second".into(), "second typing").is_none());
        disk.saved(1, "second");
        assert!(!disk.is_saving());
        assert!(disk.changed("second".into(), "second typing").is_none());
    }

    #[test]
    fn unpaired_save_advances_baseline_without_duplicate_text() {
        let mut disk = DiskText::new("a".into());
        disk.saved(1, "ab");
        assert!(disk.changed("ab".into(), "abc").is_none());
    }

    #[test]
    fn unpaired_completion_does_not_release_another_editor_save() {
        let mut disk = DiskText::new("old".into());
        disk.saving(1);
        disk.saved(2, "unpaired");
        assert!(disk.is_saving());
        disk.saved(1, "complete");
        assert!(!disk.is_saving());
    }

    #[test]
    fn metadata_fast_path_and_quiet_interval() {
        let mut disk = DiskText::new("old".into());
        let first = Some((std::time::SystemTime::now(), 3));
        disk.stamp = first;
        assert!(!disk.ready(first));
        let truncated = first.map(|(time, _)| (time, 0));
        assert!(!disk.ready(truncated));
        assert!(disk.blocked);
        disk.pending = Instant::now().checked_sub(Duration::from_millis(350));
        assert!(disk.ready(truncated));
        let complete = first.map(|(time, _)| (time, 10));
        assert!(!disk.ready(complete));
        disk.pending = Instant::now().checked_sub(Duration::from_millis(350));
        assert!(disk.ready(complete));
        disk.observed();
        assert!(!disk.ready(complete));
        assert!(!disk.blocked);
    }

    #[test]
    fn large_unicode_rewrite_has_a_valid_linear_diff() {
        let before = format!("{}old 🦀 end", "界".repeat(30_000));
        let after = format!("{}new 💚 end", "界".repeat(30_000));
        let op: OperationSeq = diff(&before, &after).into();
        assert_eq!(op.apply(&before).expect("Valid diff"), after);
    }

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
        disk.saving(1);
        assert!(
            disk.changed("saved\n".into(), "saved\nnew typing\n")
                .is_none()
        );
        disk.saved(1, "saved\n");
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
        disk.saving(1);
        disk.saved(1, "saved\n");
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
        disk.saving(1);
        assert!(
            disk.changed("partial save".into(), "old\ntyping\n")
                .is_none()
        );
        disk.saved(1, "formatted\n");
        assert!(
            disk.changed("formatted\n".into(), "formatted\ntyping\n")
                .is_none()
        );
        disk.saving_since = vec![(
            1,
            Instant::now()
                .checked_sub(SAVE_TIMEOUT)
                .expect("Clock uptime"),
        )];
        assert!(
            disk.changed("outside\n".into(), "formatted\ntyping\n")
                .is_some()
        );
    }
}
