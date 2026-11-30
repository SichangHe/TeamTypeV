// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Earlier versions of a file, read from the saved document (`.teamtypev/doc`). The document keeps
//! every change from everyone, so nothing here needs the daemon; it works with the daemon
//! stopped, and on a copy of the file made by someone else.

use anyhow::{Context, Result, bail};
use std::path::Path;

use crate::{
    config,
    document::{Document, FileVersion},
    path::RelativePath,
    sandbox,
};

/// How many version lines `history list` shows unless told otherwise.
pub const DEFAULT_LIMIT: usize = 50;

/// Loads the document the daemon saved in `directory`.
pub fn load(directory: &Path) -> Result<Document> {
    let path = directory.join(config::CONFIG_DIR).join(config::DOC_FILE);
    let bytes = sandbox::read_file(directory, &path).context(
        "No saved document: history exists only for directories where `teamtypev share` or `teamtypev join` has run",
    )?;
    Document::try_load(&bytes).context("The saved document is unreadable")
}

/// The versions of `file`, oldest first.
pub fn versions(document: &mut Document, file: &Path) -> Result<Vec<FileVersion>> {
    let relative = RelativePath::new(&file.to_string_lossy());
    let mut versions = document.file_versions(&relative);
    // Before the file was first made there is nothing to show.
    let first = versions
        .iter()
        .position(|v| v.existed)
        .unwrap_or(versions.len());
    versions.drain(..first);
    if versions.is_empty() {
        bail!("{} has no history", file.display());
    }
    Ok(versions)
}

/// The version a user means: a 1-based number as `history list` prints it, or the start (at least
/// 6 hexadecimal digits) of a change's hash, which is the same on every machine. Numbers can
/// differ between machines when peers' changes arrived in another order.
pub fn pick<'a>(versions: &'a [FileVersion], selector: &str) -> Result<&'a FileVersion> {
    if selector.len() < 6
        && let Ok(number) = selector.parse::<usize>()
    {
        return number
            .checked_sub(1)
            .and_then(|index| versions.get(index))
            .with_context(|| format!("No version {number}; there are {}", versions.len()));
    }
    if selector.len() < 6 || !selector.chars().all(|c| c.is_ascii_hexdigit()) {
        bail!("Use a version number or at least 6 hexadecimal digits of its hash");
    }
    let mut found = versions.iter().filter(|v| {
        v.hash
            .to_string()
            .starts_with(&selector.to_ascii_lowercase())
    });
    let first = found.next().context("No version has that hash")?;
    if found.next().is_some() {
        bail!("That hash start fits several versions; give more digits");
    }
    Ok(first)
}

/// `1700000000` as `2023-11-14 22:13:20Z`.
#[must_use]
pub fn format_time(seconds: i64) -> String {
    let days = seconds.div_euclid(86_400);
    let rest = seconds.rem_euclid(86_400);
    // Civil date from days since 1970-01-01 (Howard Hinnant's algorithm).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!(
        "{year:04}-{month:02}-{day:02} {:02}:{:02}:{:02}Z",
        rest / 3600,
        rest % 3600 / 60,
        rest % 60
    )
}

/// Characters added and removed going from `old` to `new`.
fn change_size(old: &str, new: &str) -> (usize, usize) {
    similar::TextDiff::from_chars(old, new)
        .iter_all_changes()
        .fold((0, 0), |(added, removed), change| match change.tag() {
            similar::ChangeTag::Insert => (added + 1, removed),
            similar::ChangeTag::Delete => (added, removed + 1),
            similar::ChangeTag::Equal => (added, removed),
        })
}

/// One line per version, newest last; only the last `limit` when there are more.
#[must_use]
pub fn list(versions: &[FileVersion], limit: usize) -> String {
    use std::fmt::Write;
    let skipped = versions.len().saturating_sub(limit);
    let mut out = String::new();
    if skipped > 0 {
        let _ = writeln!(out, "({skipped} older versions not shown; use --limit)");
    }
    let mut before = None::<&str>;
    for (index, version) in versions.iter().enumerate() {
        let shown = index >= skipped;
        let text = version.text.as_deref();
        if shown {
            let what = match (version.existed, text) {
                (false, _) => "removed".to_owned(),
                (true, None) => "binary".to_owned(),
                (true, Some(new)) => {
                    let (added, removed) = change_size(before.unwrap_or(""), new);
                    format!("+{added} -{removed} chars, {} total", new.chars().count())
                }
            };
            let _ = writeln!(
                out,
                "{:>4}  {}  {}  {:<16}  {what}",
                index + 1,
                &version.hash.to_string()[..8],
                version
                    .time
                    .map_or_else(|| "(no time recorded)".to_owned(), format_time),
                version.who.clone().unwrap_or_else(|| format!(
                    "actor {}",
                    &version.actor[..version.actor.len().min(6)]
                )),
            );
        }
        before = text;
    }
    out
}

/// Unified diff from `now` to `then`, for showing what a restore changes.
#[must_use]
pub fn diff_texts(file: &Path, now: &str, then: &str) -> String {
    let name = file.display();
    similar::TextDiff::from_lines(now, then)
        .unified_diff()
        .header(&format!("{name} (now)"), &format!("{name} (restored)"))
        .to_string()
}

/// Unified diff between two versions' texts.
#[must_use]
pub fn diff(file: &Path, from: &FileVersion, to: &FileVersion) -> String {
    let name = file.display();
    let label = |v: &FileVersion| format!("{name} ({})", &v.hash.to_string()[..8]);
    similar::TextDiff::from_lines(
        from.text.as_deref().unwrap_or(""),
        to.text.as_deref().unwrap_or(""),
    )
    .unified_diff()
    .header(&label(from), &label(to))
    .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn time_formats_as_utc() {
        assert_eq!(format_time(0), "1970-01-01 00:00:00Z");
        assert_eq!(format_time(1_700_000_000), "2023-11-14 22:13:20Z");
        assert_eq!(format_time(951_782_400), "2000-02-29 00:00:00Z");
    }
}
