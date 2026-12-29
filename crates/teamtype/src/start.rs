// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! What happens once, before the daemon has its store: gets the daemon's id, converts what an older
//! program saved, sets a damaged store aside. Design: `docs/file-store.md`.
//!
//! The conversion only reads the old files and builds a whole store next to them. 1 step puts it in
//! their place, so a kill leaves either all old or all new. The old files are removed at the first
//! orderly stop.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::Write as _;
use std::iter::repeat_with;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use anyhow::{Context, Result};
use rand::RngExt;
use tracing::{error, info, warn};

use crate::document::Document;
use crate::file_core::{Look, State};
use crate::files::{Files, shared};
use crate::git_forward;
use crate::path::RelativePath;
use crate::sandbox;
use crate::store::{self, Changed, Changes, Damaged, Displaced, Entry, Store};

const META_DIR: &str = ".teamtypev";
/// The document of older programs, as it was before its conversion.
const BACKUP: &str = "doc.before-store";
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
    convert(base_dir, actor).context("Could not convert what an older TeamTypeV saved")?;
    if is_fresh {
        store::remove(base_dir)?;
    }
    match Files::open(base_dir, now, actor, label) {
        Err(error) if error.is::<Damaged>() => {
            error!("{error:#}.");
            set_aside(base_dir)?;
            Files::open(base_dir, now, actor, label)
        }
        result => result,
    }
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
                "TeamTypeV starts anew with the files as they are on the disk. The damaged data is kept at {}, also what other programs wrote right before the last stop.",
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

/// Removes what the conversion left of the older program's files. Only after an orderly run: until
/// then, going back is possible by hand.
pub fn remove_backup(base_dir: &Path) {
    let dir = base_dir.join(META_DIR);
    if !dir.join(BACKUP).exists() {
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
        "The saved data has the form of this version now. An older TeamTypeV cannot read it. The old data is kept until the next orderly stop at {}",
        dir.join(BACKUP).display()
    );
    Ok(())
}

/// The base of every file is what the older program had last read or written there: the document's
/// text, unless a write was recorded as pending.
fn read_old(base_dir: &Path, mut doc: Document, id: &str) -> Result<Converted> {
    let dir = base_dir.join(META_DIR);
    let mut pending = match sandbox::read_file(base_dir, &dir.join("pending-writes")) {
        Ok(bytes) => postcard::from_bytes::<Vec<(String, Option<Vec<u8>>)>>(&bytes)
            .context("Could not read '.teamtypev/pending-writes'")?,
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
        let (look, place) = sandbox::look(base_dir, &base_dir.join(path));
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
                displaced.push((displaced_name, Displaced { path, base }, bytes));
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
