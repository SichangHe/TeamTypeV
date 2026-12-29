// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! What happens once, before the daemon has its store: gets the daemon's id, converts what an older
//! program saved, sets a damaged store aside. Design: `docs/file-store.md`.
//!
//! The conversion only reads the old files and builds a whole store next to them. 1 step puts it in
//! their place, so a kill leaves either all old or all new. The old files stay for
//! 30 days.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{ErrorKind, Write as _};
use std::iter::repeat_with;
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime};

use anyhow::{Context, Result};
use rand::RngExt;
use tracing::{error, info, warn};

use crate::document::Document;
use crate::editor;
use crate::file_core::{Look, State};
use crate::files::{Files, shared};
use crate::git_forward;
use crate::path::RelativePath;
use crate::sandbox;
use crate::store::{self, Changed, Changes, Damaged, Displaced, Entry, Origin, Store};
use crate::written::Written;

const META_DIR: &str = ".teamtypev";
const ANEW: &str = "TeamTypeV starts anew with the files as they are on the disk.";
/// The document of older programs, as it was before its conversion.
const BACKUP: &str = "doc.before-store";
/// For so long the older program can be put back.
const KEEP_BACKUP: Duration = Duration::from_hours(30 * 24);
/// While the conversion builds it; right after it, the old document.
const NEW: &str = "doc.new";
/// Entries that older programs kept in the shared document. Each daemon has its own under its id:
/// the bytes last merged into the document from a file whose write was pending.
const BASE_DIR: &str = ".teamtype/base/";
/// Which `displaced-*` files the document has already.
const MERGED_DIR: &str = ".teamtype/merged/";

/// Opens the store of `base_dir`, whatever is there. `is_fresh`: without what was saved before.
///
/// # Errors
///
/// See [`Files::open`] and [`store::lock`]; nothing is changed then.
pub fn open(
    base_dir: &Path,
    now: Instant,
    actor: &str,
    label: Option<&str>,
    is_fresh: bool,
) -> Result<Files> {
    // A conversion takes the document away from an older program that still runs.
    editor::ensure_alone(base_dir)?;
    convert(base_dir, actor).context("Could not convert what an older TeamTypeV saved")?;
    if is_fresh {
        store::remove(base_dir)?;
    }
    if !is_fresh && let Some(store) = lost_store(base_dir) {
        error!(
            "This directory was shared before, but what TeamTypeV saved of it is gone: '{}' is missing or empty. {ANEW} The history is lost here. Other people's copies still have theirs: to go on with them, join them from a new, empty directory, or let them join you from one.",
            store.display()
        );
    }
    let files = match Files::open(base_dir, now, actor, label) {
        Err(error) if error.is::<Damaged>() => {
            error!("{error:#}.");
            set_aside(base_dir)?;
            Files::open(base_dir, now, actor, label)
        }
        result => result,
    }?;
    remove_backup(base_dir, KEEP_BACKUP);
    Ok(files)
}

/// The store, if it is gone although this directory was shared before.
fn lost_store(base_dir: &Path) -> Option<PathBuf> {
    // The key is made right after the first store.
    let was_shared = base_dir.join(META_DIR).join("key").exists();
    let store = base_dir.join(sandbox::STORE_DIR).join(store::STORE_FILE);
    let is_there = fs::metadata(&store).map_or_else(
        |error| error.kind() != ErrorKind::NotFound,
        |store| store.len() > 0,
    );
    (was_shared && !is_there).then_some(store)
}

/// Never crash-loop on damaged data: it is kept, and the files on the disk are shared as they are.
fn set_aside(base_dir: &Path) -> Result<()> {
    let dir = base_dir.join(META_DIR);
    for n in 0.. {
        let kept = dir.join(if n == 0 {
            "doc.corrupt".to_string()
        } else {
            format!("doc.corrupt-{n}")
        });
        if sandbox::rename_to_free_name(base_dir, &dir.join("doc"), &kept)? {
            error!(
                "{ANEW} The damaged data is kept at {}, also what other programs wrote right before the last stop.",
                kept.display()
            );
            break;
        }
    }
    Ok(())
}

/// A name for this directory's daemon that survives restarts, kept in `.teamtypev/marker-id`.
///
/// # Errors
///
/// When there is one that cannot be read: with another one, changes made here before count as
/// someone else's.
pub fn load_id(base_dir: &Path) -> Result<String> {
    let file = base_dir.join(META_DIR).join("marker-id");
    // A copied `.teamtypev` carries the id of the original: two daemons with one id would make
    // different changes under one actor and sequence number. The id is tied to its directory.
    let here = fs::canonicalize(base_dir)
        .unwrap_or_else(|_| base_dir.to_path_buf())
        .display()
        .to_string();
    match sandbox::read_file(base_dir, &file) {
        Ok(bytes) => {
            if let Ok(text) = String::from_utf8(bytes)
                && let Some((id, dir)) = text.split_once('\n')
                && dir == here
                && id.len() == 16
                && id.bytes().all(|byte| byte.is_ascii_hexdigit())
            {
                return Ok(id.to_owned());
            }
        }
        Err(error) if sandbox::is_not_found(&error) => {}
        Err(error) => {
            return Err(error.context(format!("Could not read '{}'", file.display())));
        }
    }
    let id: String = repeat_with(|| format!("{:02x}", rand::rng().random::<u8>()))
        .take(8)
        .collect();
    if let Err(error) = sandbox::write_file(base_dir, &file, format!("{id}\n{here}").as_bytes()) {
        warn!("Could not save the marker id: {error:#}");
    }
    Ok(id)
}

/// Removes what the conversion left of the older program's files, if that is longer ago than `keep`.
/// Until then, going back is possible by hand: `book/src/offline-support.md` says how.
fn remove_backup(base_dir: &Path, keep: Duration) {
    let dir = base_dir.join(META_DIR);
    // Of its renaming by the conversion. The time of its last change is the older program's.
    let Ok(renamed) = dir.join(BACKUP).symlink_metadata() else {
        return;
    };
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH);
    let now = now.map_or(0, |now| now.as_secs());
    if now.saturating_sub(renamed.ctime().unsigned_abs()) < keep.as_secs() {
        return;
    }
    let is_old = |file: &PathBuf| {
        let name = file.file_name().and_then(|name| name.to_str());
        name.is_some_and(|name| {
            matches!(name, "pending-writes" | "open-files")
                || parse_kept("displaced", name).is_some()
                || parse_kept("removed", name).is_some()
        })
    };
    let files = sandbox::list_dir(base_dir, &dir);
    // The document last: as long as it is there, this is tried again.
    let files = files.into_iter().filter(is_old).chain([dir.join(BACKUP)]);
    for file in files {
        if let Err(error) = sandbox::remove_file(base_dir, &file) {
            warn!("Could not remove '{}': {error:#}", file.display());
            return;
        }
    }
}

/// What the store of an older program has, as this one saves it.
struct Converted {
    doc: Document,
    files: HashMap<RelativePath, Entry>,
    displaced: Vec<(u64, Displaced, Vec<u8>)>,
    /// The name of the old file, and what it has: nobody can tell what was changed in it.
    lost: Vec<(RelativePath, String, Vec<u8>)>,
}

fn convert(base_dir: &Path, id: &str) -> Result<()> {
    let dir = base_dir.join(META_DIR);
    let (doc, new) = (dir.join("doc"), dir.join(NEW));
    if !doc.is_file() {
        if doc.is_dir() && new.is_file() {
            // The last conversion was killed after its last step but this.
            sandbox::rename_file(base_dir, &new, &dir.join(BACKUP))?;
        }
        return Ok(());
    }
    sandbox::create_dir_all(base_dir, &new)?;
    let lock = store::lock(base_dir, &new)?;
    if !doc.is_file() {
        // Another daemon did it before this one got the lock.
        return Ok(());
    }
    for left in sandbox::list_dir(base_dir, &new) {
        sandbox::mid_point(base_dir)?;
        if left.is_dir() {
            fs::remove_dir_all(left)?;
        } else if !left.ends_with(store::LOCK_FILE) {
            fs::remove_file(left)?;
        }
    }
    let saved = sandbox::read_file(base_dir, &doc)?;
    let document = match Document::try_load(&saved) {
        Ok(document) => document,
        Err(error) => {
            error!("The saved document is damaged: {error:#}.");
            return set_aside(base_dir);
        }
    };
    let Converted {
        mut doc,
        files,
        displaced,
        lost,
    } = read_old(base_dir, document, id)?;
    for (path, name, bytes) in lost {
        let kept = dir.join(format!("lost-{name}"));
        sandbox::write_file(base_dir, &kept, &bytes)?;
        warn!(
            "It cannot be told what another program changed in {path} right before TeamTypeV stopped. Its text is kept at {}",
            kept.display()
        );
    }
    let staged = new.join("staged");
    sandbox::create_dir_all(base_dir, &staged)?;
    for (name, _, bytes) in &displaced {
        sandbox::mid_point(base_dir)?;
        let mut file = File::create_new(staged.join(sandbox::staged_name(*name)))?;
        file.write_all(bytes)?;
        file.sync_all()?;
    }
    let (mut store, _) = Store::open_in(base_dir, &new, Arc::clone(&lock))?;
    store.save(&Changed {
        changes: Changes::All(&doc.save()),
        files: files.iter().collect(),
        displaced: displaced
            .iter()
            .map(|(name, displaced, _)| (*name, Some(displaced)))
            .collect(),
        applied: vec![],
        ends_other_boot: true,
    })?;
    // Brings what is in the log into the store.
    drop(store);
    for written in [&staged, &new] {
        sandbox::sync_directory(base_dir, written)?;
    }
    let doc = dir.join("doc");
    sandbox::exchange_paths(base_dir, &new, &doc)?;
    sandbox::sync_directory(base_dir, &dir)?;
    sandbox::rename_file(base_dir, &new, &dir.join(BACKUP))?;
    info!(
        "The saved data has the form of this version now. An older TeamTypeV cannot read it. The old data is kept for 30 days at {}",
        dir.join(BACKUP).display()
    );
    Ok(())
}

/// The base of every file is what the older program had last read or written there: the document's
/// text, unless a write was recorded as pending.
fn read_old(base_dir: &Path, mut doc: Document, id: &str) -> Result<Converted> {
    let dir = base_dir.join(META_DIR);
    let mut pending = match sandbox::read_file(base_dir, &dir.join("pending-writes")) {
        Ok(bytes) => postcard::from_bytes::<Vec<(String, Option<Vec<u8>>)>>(&bytes).unwrap_or_else(
            |_| {
                // After a power cut. As the older program did.
                error!(
                    "'.teamtypev/pending-writes' is damaged. Files that differ from the shared text are taken as they are on the disk; `teamtypev history` shows earlier texts."
                );
                vec![]
            },
        ),
        Err(error) if sandbox::is_not_found(&error) => vec![],
        Err(error) => return Err(error),
    }
    .into_iter()
    .filter_map(|(path, base)| Some((RelativePath::try_new(&path).ok()?, base)))
    .collect::<HashMap<_, _>>();
    let own_markers = format!("{BASE_DIR}{id}/");
    for (path, base) in &mut pending {
        let marker = RelativePath::new(&format!("{own_markers}{}", hex(path)));
        if let Some(merged) = shared(&doc, &marker) {
            // Saved with the merge, so newer than the record.
            *base = Some(merged);
        }
    }
    let on_disk = |path: &RelativePath| {
        let (look, place) = sandbox::look(base_dir, &base_dir.join(path), &mut Written::default());
        match look {
            Look::File { bytes, .. } => (Some(bytes), place),
            _ => (None, place),
        }
    };
    let mut files = HashMap::new();
    let mut paths = doc.files();
    paths.retain(|path| !git_forward::excluded(path));
    let recorded = pending.keys().filter(|path| !git_forward::excluded(path));
    for path in paths.iter().chain(recorded) {
        let text = shared(&doc, path);
        let (found, place) = on_disk(path);
        let base = match pending.get(path) {
            Some(base) if found != text => base.clone(),
            _ => text,
        };
        let entry = Entry {
            state: State::Clean { base },
            elsewhere: place.is_elsewhere,
            ..Entry::NEW
        };
        files.insert(path.clone(), entry);
    }
    let (mut displaced, mut lost) = (vec![], vec![]);
    for file in sandbox::list_dir(base_dir, &dir) {
        let Some(name) = file.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let is_removed = name.starts_with("removed-");
        let kind = if is_removed { "removed" } else { "displaced" };
        let Some(path) = parse_kept(kind, name).filter(|_| file.extension().is_none()) else {
            continue;
        };
        let bytes = sandbox::read_file(base_dir, &file)?;
        let merged = RelativePath::new(&format!("{MERGED_DIR}{name}"));
        let was_merged = doc.file_exists(&merged);
        doc.remove_file(&merged);
        let text = shared(&doc, &path);
        let (found, _) = on_disk(&path);
        if is_removed && text.is_some() && found.is_none() {
            // The document was not saved without it: the file is not deleted, and comes back.
            files.remove(&path);
        }
        // Empty: only the name was made. The others were staged but not used.
        let is_known = [text.as_ref(), found.as_ref()].contains(&Some(&bytes));
        if was_merged || bytes.is_empty() || is_known {
            continue;
        }
        let stored = file.with_file_name(format!("{name}.base"));
        let base = match sandbox::read_file(base_dir, &stored) {
            Ok(base) => Some(Some(base)),
            Err(error) if sandbox::is_not_found(&error) => pending.get(&path).cloned(),
            Err(error) => return Err(error),
        };
        match base {
            Some(Some(base)) if base == bytes => {}
            Some(base) => {
                let displaced_name = rand::rng().random();
                let from = None;
                displaced.push((displaced_name, Displaced { path, base, from }, bytes));
            }
            None => lost.push((path, name.to_string(), bytes)),
        }
    }
    for path in doc.files() {
        let name = path.display().to_string();
        // Without an id: of even older programs.
        let has_no_id = name.starts_with(BASE_DIR) && path.components().count() == 3;
        if name.starts_with(&own_markers) || has_no_id {
            doc.remove_file(&path);
        }
    }
    let heads = doc.get_heads();
    for (path, entry) in &mut files {
        let (State::Clean { base } | State::Intent { base, .. }) = &entry.state;
        if base.is_some() && *base == shared(&doc, path) {
            entry.base_from = Some(Origin::text_at(heads.clone()));
        }
    }
    Ok(Converted {
        doc,
        files,
        displaced,
        lost,
    })
}

fn hex(path: &RelativePath) -> String {
    let mut hex = String::new();
    for byte in path.display().to_string().bytes() {
        let _ = write!(hex, "{byte:02x}");
    }
    hex
}

/// The path in the name `<kind>-<path in hexadecimal>-<anything>`.
fn parse_kept(kind: &str, name: &str) -> Option<RelativePath> {
    let (hex, _) = name
        .strip_prefix(kind)?
        .strip_prefix('-')?
        .split_once('-')?;
    let digits = hex.as_bytes().chunks(2);
    let bytes = digits.map(|digits| {
        let digits = std::str::from_utf8(digits)
            .ok()
            .filter(|it| it.len() == 2)?;
        u8::from_str_radix(digits, 16).ok()
    });
    RelativePath::try_new(&String::from_utf8(bytes.collect::<Option<_>>()?).ok()?).ok()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::os::unix::net::UnixListener;

    use tempfile::{TempDir, tempdir};

    use super::*;
    use crate::document::Content;
    use crate::sandbox::fault;

    const ID: &str = "0011223344556677";

    type Tree = BTreeMap<PathBuf, Vec<u8>>;

    /// What the older program leaves behind for 1 file, and what must become of it.
    struct Case {
        path: &'static str,
        shared: Option<&'static str>,
        disk: Option<&'static str>,
        /// The base in `pending-writes`.
        #[expect(
            clippy::option_option,
            reason = "no record, or one of a file that was not there"
        )]
        pending: Option<Option<&'static str>>,
        /// `displaced-*` or `removed-*`: its text, and its `.base`.
        kept: Option<(&'static str, &'static str, Option<&'static str>)>,
        end: Option<&'static str>,
    }

    const fn case(path: &'static str) -> Case {
        Case {
            path,
            shared: Some("one\n"),
            disk: Some("one\n"),
            pending: None,
            kept: None,
            end: Some("one\n"),
        }
    }

    /// The lines of an end say who wrote them, and where, so that no merge can be ambiguous.
    fn cases() -> Vec<Case> {
        vec![
            case("same"),
            Case {
                disk: Some("outside\none\n"),
                end: Some("outside\none\n"),
                ..case("changed while it was stopped")
            },
            Case {
                disk: None,
                end: None,
                ..case("deleted while it was stopped")
            },
            Case {
                shared: None,
                ..case("made while it was stopped")
            },
            Case {
                shared: Some("one\npeer\n"),
                pending: Some(Some("one\n")),
                end: Some("one\npeer\n"),
                ..case("not yet written")
            },
            Case {
                shared: Some("one\npeer\n"),
                disk: Some("outside\none\n"),
                pending: Some(Some("one\n")),
                end: Some("outside\none\npeer\n"),
                ..case("not yet written, then changed")
            },
            Case {
                shared: Some("one\npeer\n"),
                disk: None,
                pending: Some(None),
                end: Some("one\npeer\n"),
                ..case("not yet made")
            },
            Case {
                shared: None,
                pending: Some(Some("one\n")),
                end: None,
                ..case("not yet deleted")
            },
            Case {
                shared: None,
                disk: Some("outside\none\n"),
                pending: Some(Some("one\n")),
                end: Some("outside\none\n"),
                ..case("not yet deleted, then changed")
            },
            // A record that the last write made old, without being cleared.
            Case {
                shared: Some("one\npeer\n"),
                disk: Some("one\npeer\n"),
                pending: Some(Some("one\n")),
                end: Some("one\npeer\n"),
                ..case("written")
            },
            Case {
                shared: Some("one\npeer\n"),
                disk: Some("one\npeer\n"),
                pending: Some(Some("one\n")),
                kept: Some(("displaced", "outside\none\n", Some("one\n"))),
                end: Some("outside\none\npeer\n"),
                ..case("displaced with a change")
            },
            Case {
                shared: Some("one\npeer\n"),
                disk: Some("one\npeer\n"),
                kept: Some(("displaced", "one\n", Some("one\n"))),
                end: Some("one\npeer\n"),
                ..case("displaced")
            },
            Case {
                shared: Some("outside\none\npeer\n"),
                disk: Some("one\npeer\n"),
                pending: Some(Some("one\npeer\n")),
                kept: Some(("displaced", "outside\none\n", Some("one\n"))),
                end: Some("outside\none\npeer\n"),
                ..case("displaced and merged")
            },
            Case {
                disk: None,
                kept: Some(("removed", "one\n", None)),
                ..case("being deleted")
            },
            Case {
                shared: None,
                disk: None,
                pending: Some(Some("one\n")),
                kept: Some(("removed", "outside\none\n", None)),
                end: Some("outside\none\n"),
                ..case("being deleted, with a change")
            },
        ]
    }

    /// A folder as the older program left it when it was killed.
    fn old_folder() -> TempDir {
        let dir = tempdir().expect("made");
        let meta = dir.path().join(META_DIR);
        fs::create_dir(&meta).expect("made");
        let mut doc = Document::default();
        let mut pending = vec![];
        let set = |doc: &mut Document, name: &str, text: &str| {
            doc.set_file(Content::String(text.into()), &RelativePath::new(name));
        };
        for case in cases() {
            let path = RelativePath::new(case.path);
            if let Some(text) = case.shared {
                set(&mut doc, case.path, text);
            }
            if let Some(text) = case.disk {
                fs::write(dir.path().join(case.path), text).expect("written");
            }
            if let Some(base) = case.pending {
                pending.push((case.path.to_string(), base.map(|it| it.as_bytes().to_vec())));
            }
            if let Some((kind, text, base)) = case.kept {
                let name = format!("{kind}-{}-aB3", hex(&path));
                fs::write(meta.join(&name), text).expect("written");
                if let Some(base) = base {
                    fs::write(meta.join(format!("{name}.base")), base).expect("written");
                }
                if case.path == "displaced and merged" {
                    set(&mut doc, &format!("{MERGED_DIR}{name}"), "");
                }
            }
        }
        // Newer than the record; and one that is left from an older write.
        let marker = |path: &str| format!("{BASE_DIR}{ID}/{}", hex(&RelativePath::new(path)));
        // A peer changed the merged text, which the record does not have.
        set(&mut doc, "merged, not written", "outer side\none\npeer\n");
        fs::write(dir.path().join("merged, not written"), "outside\none\n").expect("written");
        pending.push(("merged, not written".into(), Some(b"one\n".to_vec())));
        set(&mut doc, &marker("merged, not written"), "outside\none\n");
        set(&mut doc, &marker("same"), "long ago\n");
        let others = format!("{BASE_DIR}8899aabbccddeeff/00");
        set(&mut doc, &others, "of another daemon\n");
        let pending = postcard::to_allocvec(&pending).expect("encoded");
        fs::write(meta.join("pending-writes"), pending).expect("written");
        fs::write(meta.join("doc"), doc.save()).expect("written");
        dir
    }

    fn settle(files: &mut Files, dir: &Path) -> Result<()> {
        let mut now = Instant::now();
        for _ in 0..6 {
            now += Duration::from_secs(3);
            let all = fs::read_dir(dir)?.filter_map(|entry| {
                let name = entry.ok()?.file_name();
                RelativePath::try_new(name.to_str()?).ok()
            });
            let all: Vec<_> = all
                .filter(|path| *path != RelativePath::new(META_DIR))
                .collect();
            files.reconcile(now, all, false)?;
        }
        Ok(())
    }

    fn start(dir: &Path) -> Result<Files> {
        open(dir, Instant::now(), ID, None, false)
    }

    /// All files in `dir`, without those of the store.
    fn tree(dir: &Path) -> Tree {
        let entries = fs::read_dir(dir).expect("readable");
        let files = entries.map(|entry| entry.expect("readable").path());
        let files = files.filter(|path| path.is_file());
        files
            .map(|path| (path.clone(), fs::read(path).expect("readable")))
            .collect()
    }

    fn assert_ends(files: &Files, dir: &Path, when: &str) {
        let mut ends: Vec<_> = cases().iter().map(|case| (case.path, case.end)).collect();
        ends.push(("merged, not written", Some("outer side\none\npeer\n")));
        for (path, end) in &ends {
            let disk = fs::read_to_string(dir.join(path)).ok();
            assert_eq!(disk.as_deref(), *end, "{path} on the disk, {when}");
            let text = end.map(|end| end.as_bytes().to_vec());
            let shared = shared(files.doc(), &RelativePath::new(path));
            assert_eq!(shared, text, "{path}, {when}");
        }
        let left = files.doc().files();
        let left: Vec<_> = left.iter().map(|path| path.display().to_string()).collect();
        let n_kept = ends.iter().filter(|(_, end)| end.is_some()).count();
        // And the entry of the other daemon.
        assert_eq!(left.len(), n_kept + 1, "{left:?}, {when}");
        let lost = tree(&dir.join(META_DIR));
        let lost = lost
            .keys()
            .any(|path| path.display().to_string().contains("/lost-"));
        assert!(!lost, "{when}");
    }

    #[test]
    fn an_older_programs_folder_is_converted() {
        let dir = old_folder();
        let mut files = start(dir.path()).expect("starts");
        settle(&mut files, dir.path()).expect("works");
        assert_ends(&files, dir.path(), "at once");
        drop(files);
        let mut files = start(dir.path()).expect("starts again");
        settle(&mut files, dir.path()).expect("works");
        assert_ends(&files, dir.path(), "at the next start");
        assert!(dir.path().join(META_DIR).join(BACKUP).exists());
        remove_backup(dir.path(), Duration::ZERO);
        assert_eq!(tree(&dir.path().join(META_DIR)), Tree::new());
        drop(files);
        let files = start(dir.path()).expect("starts without the old files");
        assert_ends(&files, dir.path(), "without the old files");
    }

    /// Killed at any access to the disk, and again at a later one: either the old state is there as
    /// it was, or the new one is. A start without a kill then ends the same.
    #[test]
    fn a_kill_during_the_conversion_leaves_the_old_or_the_new_state() {
        let mut n_kept = [0, 0];
        for (first, step) in (0..).map(|n| (n, 1 + n % 7)) {
            let dir = old_folder();
            let meta = dir.path().join(META_DIR);
            let (old, shared) = (tree(&meta), tree(dir.path()));
            let mut after = first;
            let mut n_kills = 0;
            loop {
                fault::arm_at_any_point(dir.path(), after, fault::Action::Crash);
                let result = convert(dir.path(), ID);
                if !fault::disarm() {
                    result.expect("nothing failed");
                    break;
                }
                n_kills += 1;
                after = after.saturating_sub(step);
                assert_eq!(tree(dir.path()), shared, "killed at {first}");
                let is_new = meta.join("doc").is_dir();
                n_kept[usize::from(is_new)] += 1;
                let mut left = tree(&meta);
                if is_new {
                    let names = [BACKUP, NEW].map(|name| left.remove(&meta.join(name)));
                    left.insert(
                        meta.join("doc"),
                        names.into_iter().flatten().next().expect("kept"),
                    );
                }
                assert_eq!(left, old, "killed at {first}");
                if n_kills > 3 {
                    break;
                }
            }
            if n_kills == 0 {
                assert!(first > 10, "only {first} accesses");
                break;
            }
            let mut files = start(dir.path()).expect("starts");
            settle(&mut files, dir.path()).expect("works");
            assert_ends(&files, dir.path(), &format!("after a kill at {first}"));
            drop(files);
            let kept = tree(&meta);
            remove_backup(dir.path(), KEEP_BACKUP);
            assert_eq!(tree(&meta), kept, "after a kill at {first}");
            assert!(kept.contains_key(&meta.join(BACKUP)), "{:?}", kept.keys());
            remove_backup(dir.path(), Duration::ZERO);
            assert_eq!(tree(&meta), Tree::new(), "after a kill at {first}");
        }
        assert!(n_kept.iter().all(|n| *n > 0), "{n_kept:?}");
    }

    /// The same for the first writes with the new store, which move files whose old records are
    /// still there.
    #[test]
    fn a_kill_right_after_the_conversion_changes_nothing_in_the_end() {
        for first in (0..).step_by(3) {
            let dir = old_folder();
            fault::arm_at_any_point(dir.path(), first, fault::Action::Crash);
            let _ = start(dir.path()).and_then(|mut files| settle(&mut files, dir.path()));
            if !fault::disarm() {
                assert!(first > 60, "only {first} accesses");
                break;
            }
            let mut files = start(dir.path()).expect("starts");
            settle(&mut files, dir.path()).expect("works");
            assert_ends(&files, dir.path(), &format!("after a kill at {first}"));
        }
    }

    #[test]
    fn a_displaced_text_without_a_base_is_kept_for_the_user() {
        let dir = old_folder();
        let meta = dir.path().join(META_DIR);
        let name = format!("displaced-{}-xyz", hex(&RelativePath::new("same")));
        fs::write(meta.join(&name), "one\nwho knows\n").expect("written");
        let mut files = start(dir.path()).expect("starts");
        settle(&mut files, dir.path()).expect("works");
        let kept = fs::read_to_string(meta.join(format!("lost-{name}"))).expect("kept");
        assert_eq!(kept, "one\nwho knows\n");
        let text = fs::read_to_string(dir.path().join("same")).expect("there");
        assert_eq!(text, "one\n");
    }

    #[test]
    fn damaged_records_do_not_stop_the_start() {
        let dir = old_folder();
        fs::write(dir.path().join(".teamtypev/pending-writes"), "").expect("written");
        let mut files = start(dir.path()).expect("starts");
        settle(&mut files, dir.path()).expect("works");
        let text = fs::read_to_string(dir.path().join("not yet written")).expect("there");
        assert_eq!(text, "one\n");
    }

    /// The files are shared as they are; what cannot be read is kept, each time under a new name.
    #[test]
    fn what_cannot_be_read_is_set_aside() {
        let dir = tempdir().expect("made");
        let meta = dir.path().join(META_DIR);
        fs::create_dir(&meta).expect("made");
        fs::write(dir.path().join("a"), "text\n").expect("written");
        fs::write(meta.join("doc"), "nonsense").expect("written");
        let start_and_settle = || {
            let mut files = start(dir.path()).expect("starts");
            settle(&mut files, dir.path()).expect("works");
            assert_eq!(files.doc().files(), [RelativePath::new("a")]);
        };
        start_and_settle();
        fs::write(meta.join("doc/store"), "more nonsense").expect("written");
        start_and_settle();
        let read = |name| fs::read(meta.join(name)).expect("kept");
        assert_eq!(read("doc.corrupt"), b"nonsense");
        assert_eq!(read("doc.corrupt-1/store"), b"more nonsense");
        assert!(read("doc/store").len() > 1000);
    }

    /// `--init`: without the saved history, whichever program saved it.
    /// An older program that still shares the folder has no lock, but answers at its socket.
    #[test]
    fn nothing_changes_while_an_older_program_runs() {
        let dir = old_folder();
        let meta = dir.path().join(META_DIR);
        let old_program = UnixListener::bind(meta.join("socket")).expect("listens");
        let files = || {
            let read = |path: PathBuf| (fs::read(&path).ok(), path);
            let paths = sandbox::list_dir(dir.path(), &meta).into_iter();
            paths.map(read).collect::<Vec<_>>()
        };
        let before = files();
        for is_fresh in [false, true] {
            let now = Instant::now();
            let error = open(dir.path(), now, ID, None, is_fresh).expect_err("refused");
            assert!(error.to_string().contains("already runs"), "{error:#}");
        }
        assert_eq!(files(), before);
        drop(old_program);
        start(dir.path()).expect("starts");
    }

    #[test]
    fn a_fresh_start_forgets_the_history() {
        for is_old in [true, false] {
            let dir = old_folder();
            if !is_old {
                drop(start(dir.path()).expect("starts"));
            }
            let files = open(dir.path(), Instant::now(), ID, None, true).expect("starts");
            assert_eq!(files.doc().files(), [], "{is_old}");
            assert!(dir.path().join("same").exists());
        }
    }

    /// The user is told, since the history went with it; not at a first start.
    #[test]
    fn a_store_that_is_gone_is_noticed() {
        let dir = tempdir().expect("made");
        let meta = dir.path().join(META_DIR);
        fs::create_dir(&meta).expect("made");
        let is_lost = || lost_store(dir.path()).is_some();
        assert!(!is_lost(), "never shared");
        drop(start(dir.path()).expect("starts"));
        fs::write(meta.join("key"), "secret").expect("written");
        assert!(!is_lost());
        for damage in [
            (|dir| fs::remove_dir_all(dir)) as fn(&Path) -> std::io::Result<()>,
            |dir| fs::remove_file(dir.join("store")),
            |dir| fs::write(dir.join("store"), ""),
            |dir| fs::remove_dir_all(dir).and_then(|()| fs::create_dir(dir)),
        ] {
            damage(&meta.join("doc")).expect("works");
            assert!(is_lost());
            drop(start(dir.path()).expect("starts"));
            assert!(!is_lost());
        }
    }

    /// Another id would count all that was typed here before as someone else's.
    #[test]
    fn an_id_that_cannot_be_read_stops_the_start() {
        let dir = tempdir().expect("made");
        let id = load_id(dir.path()).expect("made");
        assert_eq!(load_id(dir.path()).expect("read"), id);
        let file = dir.path().join(META_DIR).join("marker-id");
        fs::remove_file(&file).expect("removed");
        fs::create_dir(&file).expect("made");
        load_id(dir.path()).expect_err("cannot be read");
    }
}
