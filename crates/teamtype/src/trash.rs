// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! A bounded safety net: before an edit removes most of a file, its text is kept in
//! `.teamtypev/trash`. The history in the document has it too, but a file of its own is found
//! without any tool. A mass deletion ([`keep`]) and a text that only the trash keeps
//! ([`keep_whole`], then [`prune`] if wanted) go there; [`prune`] leaves at most [`MAX_ENTRIES`]
//! files and [`MAX_TOTAL_BYTES`] bytes, deleting the oldest first.

use std::io::Write as _;
use std::path::{Path, PathBuf};

use crate::{path::RelativePath, sandbox};

pub const MAX_ENTRIES: usize = 20;
pub const MAX_TOTAL_BYTES: u64 = 16 * 1024 * 1024;
/// Larger texts are not kept here (the history still has them).
pub const MAX_ENTRY_BYTES: usize = 4 * 1024 * 1024;
/// Edits that remove fewer characters than this are never kept.
pub const MIN_DELETED_CHARS: usize = 40;

/// Whether an edit that deletes `deleted` of the `total` characters of a file is a mass deletion:
/// at least [`MIN_DELETED_CHARS`], and at least four fifths of the text.
#[must_use]
pub const fn is_mass_deletion(total: usize, deleted: usize) -> bool {
    deleted >= MIN_DELETED_CHARS && deleted.saturating_mul(5) >= total.saturating_mul(4)
}

/// Whether turning `old` into `new` throws away most of `old`: what stays is at most the common
/// start and end, and that is under a fifth of `old` (or `old` is mostly deleted).
#[must_use]
pub fn mostly_replaced(old: &str, new: &str) -> bool {
    let old: Vec<char> = old.chars().collect();
    let new: Vec<char> = new.chars().collect();
    let start = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
    let end = old[start..]
        .iter()
        .rev()
        .zip(new[start..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    is_mass_deletion(old.len(), old.len() - start - end)
}

/// Which of the entries (oldest first, with their sizes) to delete so that at most
/// [`MAX_ENTRIES`] entries and [`MAX_TOTAL_BYTES`] bytes stay: the oldest ones, as few as
/// possible. The newest entry stays whatever its size (its size is at most [`MAX_ENTRY_BYTES`]).
#[must_use]
pub fn to_prune(sizes: &[u64]) -> usize {
    let mut drop = sizes.len().saturating_sub(MAX_ENTRIES);
    let mut total: u64 = sizes[drop..].iter().sum();
    while drop + 1 < sizes.len() && total > MAX_TOTAL_BYTES {
        total -= sizes[drop];
        drop += 1;
    }
    drop
}

fn folder(base_dir: &Path) -> PathBuf {
    base_dir.join(crate::config::CONFIG_DIR).join("trash")
}

/// A file name that sorts by time and says which file it held.
fn entry_name(now_ms: u128, sequence: u64, path: &RelativePath) -> String {
    let slug: String = path
        .to_string()
        .chars()
        .map(|c| {
            if c.is_alphanumeric() || matches!(c, '.' | '-') {
                c
            } else {
                '_'
            }
        })
        .take(60)
        .collect();
    format!("{now_ms:016}-{sequence:06}-{slug}")
}

/// Keeps `text` of `path` in the trash folder, then prunes. Failures are logged, never raised:
/// the edit that triggers this must go on.
pub fn keep(base_dir: &Path, path: &RelativePath, text: &str, sequence: u64) {
    if text.len() > MAX_ENTRY_BYTES {
        tracing::warn!(
            "{path} is too large for the trash ({} bytes); the history has it.",
            text.len()
        );
        return;
    }
    match keep_whole(base_dir, path, text, sequence) {
        Ok(file) => {
            tracing::info!(
                "An edit removed most of {path}; its text is in {}.",
                file.display()
            );
            prune(base_dir);
        }
        Err(error) => {
            tracing::warn!("Could not keep the text of {path} in the trash: {error:#}");
        }
    }
}

/// The same, whatever the length, also of what is no text. Returns the file that has it, which no
/// other copy is ever written to, also by another process. Prunes nothing: a caller that deletes
/// what it copied must not delete an earlier copy with it.
pub fn keep_whole(
    base_dir: &Path,
    path: &RelativePath,
    text: &(impl AsRef<[u8]> + ?Sized),
    sequence: u64,
) -> anyhow::Result<PathBuf> {
    let now_ms = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_millis());
    keep_at(base_dir, path, text.as_ref(), now_ms, sequence)
}

fn keep_at(
    base_dir: &Path,
    path: &RelativePath,
    text: &[u8],
    now_ms: u128,
    mut sequence: u64,
) -> anyhow::Result<PathBuf> {
    let (file, mut made) = loop {
        let file = folder(base_dir).join(entry_name(now_ms, sequence, path));
        if let Some(made) = sandbox::create_new_file(base_dir, &file)? {
            break (file, made);
        }
        sequence += 1;
    };
    sandbox::mid_point(base_dir)
        .and_then(|()| Ok(made.write_all(text)?))
        .inspect_err(|_| {
            // A part of the text would pass for the copy.
            let _ = sandbox::remove_file(base_dir, &file);
        })?;
    Ok(file)
}

/// An entry of `path` that has exactly `text`.
pub fn find(base_dir: &Path, path: &RelativePath, text: &str) -> Option<PathBuf> {
    // Without the time and the number before the name.
    let slug = entry_name(0, 0, path).splitn(3, '-').nth(2)?.to_owned();
    let mut entries = std::fs::read_dir(folder(base_dir)).ok()?;
    entries.find_map(|entry| {
        let entry = entry.ok()?;
        let name = entry.file_name().into_string().ok()?;
        let is_of_path = name.splitn(3, '-').nth(2) == Some(&slug);
        let file = entry.path();
        (is_of_path && std::fs::read_to_string(&file).is_ok_and(|it| it == text)).then_some(file)
    })
}

/// Deletes the oldest entries beyond the bounds.
pub fn prune(base_dir: &Path) {
    let mut entries: Vec<(String, u64)> = std::fs::read_dir(folder(base_dir))
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .filter_map(|e| Some((e.file_name().into_string().ok()?, e.metadata().ok()?.len())))
        .collect();
    entries.sort();
    let sizes: Vec<u64> = entries.iter().map(|(_, size)| *size).collect();
    if sizes.is_empty() {
        return;
    }
    for (name, _) in &entries[..to_prune(&sizes)] {
        let _ = sandbox::remove_file(base_dir, &folder(base_dir).join(name));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_copy_that_could_not_be_written_leaves_no_file() {
        use crate::sandbox::fault::{Action, arm_at_any_point};
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let path = RelativePath::new("f");
        // At each step of writing it.
        for n_before in 0..8 {
            arm_at_any_point(&base_dir, n_before, Action::Fail);
            let kept = keep_whole(&base_dir, &path, "typed", 0);
            let files = std::fs::read_dir(folder(&base_dir)).into_iter().flatten();
            let texts: Vec<String> = files
                .filter_map(|file| std::fs::read_to_string(file.ok()?.path()).ok())
                .collect();
            assert!(
                texts.iter().all(|text| text == "typed"),
                "{n_before}: {texts:?}"
            );
            assert!(kept.is_err() || !texts.is_empty(), "{n_before}");
        }
    }

    #[test]
    fn a_copy_never_takes_the_name_of_another() {
        let directory = tempfile::tempdir().expect("a directory");
        let base_dir = directory.path().canonicalize().expect("canonical");
        let path = RelativePath::new("f");
        // In the same millisecond, with the same number, as 2 processes have them.
        let kept = ["one", "two"].map(|text| {
            let file = keep_at(&base_dir, &path, text.as_bytes(), 1, 0).expect("kept");
            (file, text)
        });
        for (file, text) in kept {
            assert_eq!(std::fs::read_to_string(file).expect("there"), text);
        }
    }

    #[test]
    fn mass_deletion_needs_size_and_share() {
        assert!(!is_mass_deletion(39, 39));
        assert!(is_mass_deletion(40, 40));
        assert!(is_mass_deletion(100, 80));
        assert!(!is_mass_deletion(100, 79));
        assert!(!is_mass_deletion(10_000, 100));
    }

    #[test]
    fn pruning_keeps_the_newest_within_the_bounds() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let mut rng = StdRng::seed_from_u64(7);
        for _ in 0..2000 {
            let n = rng.random_range(1..60);
            let sizes: Vec<u64> =
                std::iter::repeat_with(|| rng.random_range(0..=MAX_ENTRY_BYTES as u64))
                    .take(n)
                    .collect();
            let drop = to_prune(&sizes);
            let kept = &sizes[drop..];
            assert!(!kept.is_empty(), "the newest stays");
            assert!(kept.len() <= MAX_ENTRIES);
            assert!(kept.iter().sum::<u64>() <= MAX_TOTAL_BYTES);
            // As few as possible: bringing back the next older one would break a bound.
            if drop > 0 {
                assert!(
                    kept.len() == MAX_ENTRIES
                        || kept.iter().sum::<u64>() + sizes[drop - 1] > MAX_TOTAL_BYTES
                );
            }
        }
    }
}
