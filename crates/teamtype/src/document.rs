// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::borrow::Cow;
use std::collections::HashMap;
use std::fmt::Write;

use anyhow::bail;
use anyhow::{Context, Result};
use automerge::{
    AutoCommit, ChangeHash, ConcreteTextValue, ObjId, ObjType, Patch, PatchAction, PatchLog, Prop,
    ReadDoc, ScalarValue, TextEncoding, Value,
    legacy::{Key, OpType},
    sync::{Message as AutomergeSyncMessage, State as AutomergeSyncState, SyncDoc},
    transaction::Transactable,
};
use dissimilar::Chunk;
use tracing::{debug, error, info, warn};

use crate::{
    path::RelativePath,
    perf,
    types::{EditorTextDelta, PatchEffect, TextDelta},
};

/// Document entries (under `files`, but not files) that say which text objects were copied to
/// which file, and how much: see `Document::save_displaced_text`.
pub const DISPLACED_PREFIX: &str = ".teamtype/displaced/";

/// Identifies the sharer's history; set when the sharer starts a new one.
/// This CRDT key is not a disk path; keeping it preserves existing fork histories.
/// The entry holds the id after one byte that is not text.
pub const HISTORY_ID: &str = ".teamtype/history";

/// Whether `path` is an entry that TeamTypeV keeps for itself in the document, such as
/// `.teamtype/history`, and not a user's file; users are not told about these.
#[must_use]
pub fn is_internal(path: &RelativePath) -> bool {
    path.starts_with(".teamtype")
}

/// The characters of `new` that are not part of a longest common subsequence with `old`, in
/// order: what was typed into `old` since, wherever it went.
fn inserted_since(old: &str, new: &str) -> String {
    let (old, new): (Vec<char>, Vec<char>) = (old.chars().collect(), new.chars().collect());
    // Too long for the table: take everything (a copy repeats text rather than losing it).
    if old.len().saturating_mul(new.len()) > 16_000_000 {
        return new.into_iter().collect();
    }
    let width = new.len() + 1;
    let mut table = vec![0u32; (old.len() + 1) * width];
    for i in (0..old.len()).rev() {
        for j in (0..new.len()).rev() {
            table[i * width + j] = if old[i] == new[j] {
                table[(i + 1) * width + j + 1] + 1
            } else {
                table[(i + 1) * width + j].max(table[i * width + j + 1])
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    let mut inserted = String::new();
    while j < new.len() {
        if i < old.len() && old[i] == new[j] {
            i += 1;
            j += 1;
        } else if i < old.len() && table[(i + 1) * width + j] >= table[i * width + j + 1] {
            i += 1;
        } else {
            inserted.push(new[j]);
            j += 1;
        }
    }
    inserted
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Content {
    String(String),
    Bytes(Vec<u8>),
}

/// Encapsulates the Automerge `AutoCommit` and provides a generic interface,
/// s.t. we don't need to worry about automerge internals elsewhere.
///
/// The interface allows us to apply changes to the CRDT in two ways:
/// - synchronization with other CRDTs through sync messages
/// - applying a delta (coming from an editor) directly
///
/// Furthermore, there's a way to retrieve and initialize the content.
#[derive(Debug)]
#[must_use]
pub struct Document {
    files: HashMap<RelativePath, Content>,
    doc: AutoCommit,
    /// Files made or changed by `save_displaced_text`, not yet reported to the daemon.
    conflict_copies: Vec<RelativePath>,
    /// See `take_lost_texts`.
    lost_texts: Vec<(RelativePath, String)>,
    /// Who the changes made here are recorded as (change message); the time is recorded too.
    label: Option<String>,
    /// The heads when it was last saved, once known.
    saved_heads: Option<Vec<ChangeHash>>,
}

/// One state of a file in the document's history: what a change (with everything before it)
/// made the file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileVersion {
    pub hash: ChangeHash,
    /// Hexadecimal actor id of the change.
    pub actor: String,
    /// Seconds since the epoch; `None` for changes made before times were recorded.
    pub time: Option<i64>,
    /// The name recorded with the change, if any.
    pub who: Option<String>,
    /// The state the whole document had right after this change; `file_content_at` takes it.
    pub heads: Vec<ChangeHash>,
    /// The file's text after the change; `None` when the file did not exist or is binary.
    pub text: Option<String>,
    pub existed: bool,
}

/// A change's hash covers its time, so a test that must repeat exactly fixes the time of the
/// changes its thread makes.
#[cfg(test)]
pub(crate) mod test_clock {
    thread_local! {
        pub static NOW: std::cell::Cell<Option<i64>> = const { std::cell::Cell::new(None) };
    }

    /// Fixes the time of the changes this thread makes from now on.
    pub fn fix(seconds: i64) {
        NOW.with(|now| now.set(Some(seconds)));
    }
}

impl Default for Document {
    fn default() -> Self {
        // We're baking a single static initial state into the binary rather than generating new documents
        // from a random seed in each client so that documents created by independent peers can be merged.
        // See build.rs for how to force a rebuild of this initial state, but be aware updating the initial
        // state is a breaking change that will make TeamTypeV peers incompatible with each other.
        // See https://automerge.org/docs/cookbook/modeling-data/#setting-up-an-initial-document-structure
        let initial_automerge_doc_bytes = include_bytes!("initial_automerge_doc.bin");
        Self::load(initial_automerge_doc_bytes)
    }
}

impl Document {
    // TODO: use sth like try_load + Result to bubble up potential errors.
    /// Loads every intact change; a torn tail (a crash while appending) is dropped.
    pub fn try_load(bytes: &[u8]) -> Result<Self> {
        let doc = if let Ok(doc) = AutoCommit::load(bytes) {
            doc
        } else {
            // Automerge's lenient load keeps the first chunk (the last full save) and drops
            // every change appended after it, not only the damaged one. Reading the bytes
            // again into that document adds the changes up to the damaged one.
            let mut doc = AutoCommit::load_with_options(
                bytes,
                automerge::LoadOptions::new().on_partial_load(automerge::OnPartialLoad::Ignore),
            )?;
            if let Err(error) = doc.load_incremental(bytes) {
                tracing::warn!("Only the last full save could be loaded: {error:#}");
            }
            doc
        };
        let mut result = Self {
            files: HashMap::default(),
            doc,
            conflict_copies: vec![],
            lost_texts: vec![],
            label: None,
            saved_heads: None,
        };
        result.update_files();
        Ok(result)
    }

    pub fn load(bytes: &[u8]) -> Self {
        let doc =
            AutoCommit::load(bytes).expect("Failed to load Automerge document from given bytes");
        let mut result = Self {
            files: HashMap::default(),
            doc,
            conflict_copies: vec![],
            lost_texts: vec![],
            label: None,
            saved_heads: None,
        };
        result.update_files();
        result
    }

    /// Records who makes the changes from now on.
    pub fn set_label(&mut self, label: &str) {
        self.label = Some(label.to_owned());
    }

    /// Closes the changes made so far into one change that carries the label and the time.
    /// (An empty set of changes makes no change.) Runs before anything reads the document's
    /// changes: saving, syncing, and asking for heads.
    fn seal(&mut self) {
        // Automerge opens a transaction to commit nothing. For an actor without changes, as when
        // someone only reads along, that adds the actor to the whole document and removes it again:
        // about 100 ms for a book, several times per message.
        if self.doc.pending_ops() == 0 {
            return;
        }
        let now = web_time::SystemTime::now()
            .duration_since(web_time::UNIX_EPOCH)
            .map_or(0, |d| i64::try_from(d.as_secs()).unwrap_or(0));
        #[cfg(test)]
        let now = test_clock::NOW.with(std::cell::Cell::get).unwrap_or(now);
        let mut options = automerge::transaction::CommitOptions::default().with_time(now);
        if let Some(label) = &self.label {
            options = options.with_message(label.clone());
        }
        self.doc.commit_with(options);
    }

    /// Every change in the order they were made here or arrived, with the state of `file_path`
    /// after each one that changed it (or the file's existence).
    pub fn file_versions(&mut self, file_path: &RelativePath) -> Vec<FileVersion> {
        self.seal();
        let metas: Vec<_> = self
            .doc
            .get_changes_meta(&[])
            .into_iter()
            .map(automerge::ChangeMetadata::into_owned)
            .collect();
        let mut heads: Vec<ChangeHash> = vec![];
        let mut versions: Vec<FileVersion> = vec![];
        for meta in metas {
            heads.retain(|head| !meta.deps.contains(head));
            heads.push(meta.hash);
            let text = self.file_content_at(file_path, &heads).ok();
            let existed = text.is_some() || self.get_bytes_at(file_path, &heads).is_ok();
            let unchanged = versions
                .last()
                .is_some_and(|last| last.text == text && last.existed == existed);
            if unchanged {
                // Later changes to other files, or ones that left this file as it was: fold in.
                continue;
            }
            versions.push(FileVersion {
                hash: meta.hash,
                actor: meta.actor.to_hex_string(),
                time: (meta.timestamp > 0).then_some(meta.timestamp),
                who: meta.message.map(Cow::into_owned),
                heads: heads.clone(),
                text,
                existed,
            });
        }
        versions
    }

    #[must_use]
    pub fn save(&mut self) -> Vec<u8> {
        self.seal();
        self.saved_heads = Some(self.doc.get_heads());
        self.doc.save()
    }

    /// The whole document, without moving the cursor that `save_incremental` saves from. Tests
    /// that inspect a live daemon's document need it: `save` there would make the daemon's next
    /// incremental save skip changes.
    #[cfg(test)]
    #[must_use]
    pub fn save_copy(&mut self) -> Vec<u8> {
        self.seal();
        self.doc.fork().save()
    }

    #[must_use]
    pub fn save_incremental(&mut self) -> Vec<u8> {
        self.seal();
        // Automerge reads through the whole document even to find nothing new, which takes tens of
        // milliseconds for a book, and saving happens several times per keystroke.
        let heads = Some(self.doc.get_heads());
        if self.saved_heads == heads {
            return vec![];
        }
        self.saved_heads = heads;
        self.doc.save_incremental()
    }

    /// Every change that is not among these heads and what came before them, for `try_load` after
    /// what was saved up to there. Moves no cursor.
    #[must_use]
    pub fn save_after(&mut self, heads: &[ChangeHash]) -> Vec<u8> {
        self.seal();
        self.doc.save_after(heads)
    }

    /// How many operations it has: about 1 for each character typed or deleted.
    pub fn n_operations(&mut self) -> usize {
        self.seal();
        usize::try_from(self.doc.stats().num_ops).unwrap_or(usize::MAX)
    }

    /// Makes the document's later changes come from the actor with this hexadecimal id.
    pub fn set_actor_from_hex(&mut self, hex: &str) {
        if let Ok(actor) = automerge::ActorId::try_from(hex) {
            self.doc.set_actor(actor);
        }
    }

    #[must_use]
    pub fn actor_id(&self) -> String {
        self.doc.get_actor().to_hex_string()
    }

    #[cfg(test)]
    #[must_use]
    pub fn receive_sync_message_log_patches(
        &mut self,
        message: AutomergeSyncMessage,
        peer_state: &mut AutomergeSyncState,
    ) -> Vec<Patch> {
        self.try_receive_sync_message_log_patches(message, peer_state)
            .expect("Failed to apply sync message to Automerge document")
    }

    /// A peer's sync message can be one Automerge refuses (for example a second, different change
    /// with the same actor and sequence number). Then the error is returned, `peer_state` is
    /// restored, and the files cache is not touched.
    pub fn try_receive_sync_message_log_patches(
        &mut self,
        message: AutomergeSyncMessage,
        peer_state: &mut AutomergeSyncState,
    ) -> Result<Vec<Patch>> {
        self.seal();
        let timer = perf::timer("doc.sync.text_objects");
        let before = self.visible_text_objects();
        timer.done(&[("files", self.files.len() as u64)]);
        let mut patch_log = PatchLog::active();
        let heads_before = self.doc.get_heads();
        let state_before = peer_state.clone();
        let timer = perf::timer("doc.sync.automerge");
        let received =
            self.doc
                .sync()
                .receive_sync_message_log_patches(peer_state, message, &mut patch_log);
        timer.done(&[]);
        if let Err(error) = received {
            *peer_state = state_before;
            return Err(error.into());
        }
        let timer = perf::timer("doc.sync.patches");
        let patches =
            self.replaced_text_objects_as_puts(self.doc.make_patches(&mut patch_log), &before);
        timer.done(&[("patches", patches.len() as u64)]);

        self.find_lost_texts(&patches, &before, &heads_before);

        // Update files cache.
        let cache_timer = perf::timer("doc.sync.cache");
        for patch in &patches {
            match PatchEffect::from_patch(patch) {
                PatchEffect::FileChange(file_text_delta) => {
                    let old_text = if let Some(Content::String(old_text)) =
                        self.files.get(&file_text_delta.file_path)
                    {
                        old_text
                    } else {
                        // File does not exist yet, create an empty one.
                        self.files.insert(
                            file_text_delta.file_path.clone(),
                            Content::String(String::new()),
                        );
                        // And set old_text to the empty string.
                        ""
                    };
                    // The delta should always fit. If it does not, the cache is wrong: read the
                    // text from the document instead of crashing.
                    let new_text = match file_text_delta.delta.apply_to(old_text) {
                        Ok(new_text) => new_text,
                        Err(error) => {
                            error!(
                                "A patch for {} does not fit the cached text ({error:#}); rereading it from the document.",
                                file_text_delta.file_path
                            );
                            self.text_obj(&file_text_delta.file_path)
                                .ok()
                                .and_then(|obj| self.doc.text(&obj).ok())
                                .unwrap_or_default()
                        }
                    };
                    self.files
                        .insert(file_text_delta.file_path, Content::String(new_text));
                }
                PatchEffect::FileRemoval(path) => {
                    // A removal is also reported when a peer's file of the same name replaced
                    // ours. That file starts empty and later patches fill it; without an entry
                    // here an empty one would be missing from the cache but present in the doc.
                    if self.text_obj(&path).is_ok() {
                        self.files.insert(path, Content::String(String::new()));
                    } else {
                        self.files.remove(&path);
                    }
                }
                PatchEffect::FileBytes(path, patch_bytes) => {
                    // Concurrent puts at one path are reported one by one, the loser's too;
                    // the visible value is what the document holds now.
                    let visible = self
                        .top_level_map_obj("files")
                        .ok()
                        .and_then(|files| match self.doc.get(files, &path).ok()? {
                            Some((Value::Scalar(scalar), _)) => match scalar.as_ref() {
                                ScalarValue::Bytes(bytes) => Some(bytes.clone()),
                                _ => None,
                            },
                            _ => None,
                        });
                    match visible {
                        Some(bytes) => self.files.insert(path, Content::Bytes(bytes)),
                        None => self.files.insert(path, Content::Bytes(patch_bytes)),
                    };
                }
                PatchEffect::NoEffect => {
                    // Nothing to do.
                }
            }
        }

        cache_timer.done(&[]);
        self.save_displaced_text(&before);
        Ok(patches)
    }

    /// Remembers in the document that the text object `obj` was copied to the file `copy`, up to
    /// `copied`: the memory must survive a restart, or text that arrives later would be lost.
    fn record_displaced(&mut self, obj: &ObjId, copy: &RelativePath, copied: &str) {
        let mut key = DISPLACED_PREFIX.to_owned();
        for byte in obj.to_bytes() {
            let _ = write!(key, "{byte:02x}");
        }
        if let Ok(file_map) = self.top_level_map_obj("files") {
            let _ = self.doc.put(
                file_map,
                key,
                format!("{}\n{copied}", copy.display()).into_bytes(),
            );
        }
    }

    /// The text objects copied by `save_displaced_text`: the object, its file, the text copied.
    fn displaced_entries(&self) -> Vec<(ObjId, RelativePath, String)> {
        let Ok(file_map) = self.top_level_map_obj("files") else {
            return vec![];
        };
        self.doc
            .keys(&file_map)
            .filter_map(|key| {
                let hex = key.strip_prefix(DISPLACED_PREFIX)?;
                let bytes: Vec<u8> = (0..hex.len())
                    .step_by(2)
                    .map(|at| u8::from_str_radix(hex.get(at..at + 2)?, 16).ok())
                    .collect::<Option<_>>()?;
                let obj = ObjId::try_from(bytes.as_slice()).ok()?;
                let Some((Value::Scalar(scalar), _)) =
                    self.doc.get(&file_map, key.as_str()).ok()?
                else {
                    return None;
                };
                let ScalarValue::Bytes(value) = scalar.as_ref() else {
                    return None;
                };
                let value = String::from_utf8_lossy(value);
                let (copy, copied) = value.split_once('\n')?;
                Some((obj, RelativePath::try_new(copy).ok()?, copied.to_owned()))
            })
            .collect()
    }

    /// Files that peers deleted since the last call without knowing all of their text here: what
    /// was typed meanwhile went with them. Each with its whole text.
    pub fn take_lost_texts(&mut self) -> Vec<(RelativePath, String)> {
        std::mem::take(&mut self.lost_texts)
    }

    /// To call before the files cache is updated. `before`: the text object shown for each file
    /// before the sync message, and the heads then.
    fn find_lost_texts(
        &mut self,
        patches: &[Patch],
        before: &HashMap<RelativePath, ObjId>,
        heads_before: &[ChangeHash],
    ) {
        let mut removed: HashMap<RelativePath, &ObjId> = HashMap::new();
        for patch in patches {
            if let PatchEffect::FileRemoval(path) = PatchEffect::from_patch(patch)
                && let Some(object) = before.get(&path)
                && self.text_obj(&path).is_err()
            {
                removed.insert(path, object);
            }
        }
        if removed.is_empty() {
            return;
        }
        let mut lost: HashMap<&RelativePath, bool> = HashMap::new();
        for change in self.doc.get_changes(heads_before) {
            for op in change.decode().operations {
                if op.action == OpType::Delete
                    && let Key::Map(key) = &op.key
                    && let Some((path, object)) = removed.get_key_value(&RelativePath::new(key))
                    && let Some(Content::String(text)) = self.files.get(path)
                {
                    let known = self.doc.text_at(object, change.deps());
                    let is_lost = known.ok().as_ref() != Some(text);
                    // Someone else may have deleted it with all of its text.
                    *lost.entry(path).or_insert(true) &= is_lost;
                }
            }
        }
        for (path, is_lost) in lost {
            if is_lost
                && let Some(Content::String(text)) = self.files.get(path)
                && !text.trim().is_empty()
            {
                self.lost_texts.push((path.clone(), text.clone()));
            }
        }
    }

    /// Files made since the last call by `save_displaced_text`.
    pub fn take_conflict_copies(&mut self) -> Vec<RelativePath> {
        std::mem::take(&mut self.conflict_copies)
    }

    /// The name of a copy that keeps a text of `path` next to it:
    /// `<name>.conflict-<actor>-<counter>`.
    pub fn conflict_copy(&self, path: &RelativePath, counter: u64) -> RelativePath {
        let hex: String = self
            .doc
            .get_actor()
            .to_hex_string()
            .chars()
            .take(8)
            .collect();
        RelativePath::new(&format!("{}.conflict-{hex}-{counter}", path.display()))
    }

    /// Peers that create the same new file concurrently each make a text object under one key.
    /// The document shows one, and the text of the others would be gone for everyone. When the
    /// object this document's actor made is the one that stopped being shown, its text is saved
    /// in a file of its own, `<name>.conflict-<actor>-<counter>`, which then reaches everyone
    /// like any file. Only the author acts, so the text is saved exactly once, and the file is
    /// made in the same change as the one that displaced the text, so no save or crash in
    /// between can lose it. `before` holds the text object shown for each file before the sync
    /// message.
    fn save_displaced_text(&mut self, before: &HashMap<RelativePath, ObjId>) {
        let own = self.doc.get_actor().clone();
        // Changes peers made to an object after it stopped being shown (they had not heard of
        // the conflict yet) go to its file too.
        for (obj, copy, copied) in self.displaced_entries() {
            // Only the author copies: every peer sees the entry.
            if !matches!(&obj, ObjId::Id(_, actor, _) if *actor == own) {
                continue;
            }
            let Ok(text) = self.doc.text(&obj) else {
                continue;
            };
            if text == copied {
                continue;
            }
            let gained = inserted_since(&copied, &text);
            self.record_displaced(&obj, &copy, &text);
            let Some(Content::String(current)) = self.files.get(&copy) else {
                continue;
            };
            if gained.is_empty() {
                continue;
            }
            let mut delta = TextDelta::default();
            delta.retain(current.chars().count());
            delta.insert(&gained);
            if self.apply_delta_to_doc(&delta, &copy).is_ok() {
                self.conflict_copies.push(copy);
            }
        }
        for (path, was) in before {
            let ObjId::Id(counter, actor, _) = was else {
                continue;
            };
            if *actor != own || self.text_obj(path).is_ok_and(|now| now == *was) {
                continue;
            }
            // A deletion or sequential replacement removes the old object from the key.
            // Only a concurrent creation leaves it among the conflicting values.
            let Ok(files) = self.top_level_map_obj("files") else {
                continue;
            };
            if !self
                .doc
                .get_all(files, path)
                .is_ok_and(|values| values.len() > 1 && values.iter().any(|(_, id)| id == was))
            {
                continue;
            }
            let Ok(text) = self.doc.text(was) else {
                continue;
            };
            let shown = match self.files.get(path) {
                Some(Content::String(shown)) => shown.clone(),
                _ => String::new(),
            };
            if text.trim().is_empty() || text == shown {
                continue;
            }
            let copy = self.conflict_copy(path, *counter);
            if self.file_exists(&copy) {
                continue;
            }
            info!("Peers created {path} at the same time; saving your text in {copy}.");
            self.set_file(Content::String(text.clone()), &copy);
            self.record_displaced(was, &copy, &text);
            self.conflict_copies.push(copy);
        }
    }

    fn visible_bytes(&self, key: &str) -> Option<Vec<u8>> {
        let files = self.top_level_map_obj("files").ok()?;
        match self.doc.get(files, key).ok()? {
            Some((Value::Scalar(scalar), _)) => match scalar.as_ref() {
                ScalarValue::Bytes(bytes) => Some(bytes.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    fn visible_text_objects(&self) -> HashMap<RelativePath, ObjId> {
        self.files
            .keys()
            .filter_map(|path| Some((path.clone(), self.text_obj(path).ok()?)))
            .collect()
    }

    /// When peers concurrently create the same path, Automerge may switch the visible text object
    /// but report only `Conflict`, followed by the new object's text as edits of the old one, or
    /// nothing at all when the object's text was already in the document (it lost an earlier
    /// conflict, or the winner was deleted). A receiver would insert that text into the old
    /// text or never learn it. Report the switch as what it is: a new text object at that path,
    /// like `PutMap`, followed by exactly that object's current text.
    fn replaced_text_objects_as_puts(
        &self,
        patches: Vec<Patch>,
        before: &HashMap<RelativePath, ObjId>,
    ) -> Vec<Patch> {
        let mut out = vec![];
        let mut switched: Vec<(String, ObjId)> = vec![];
        for mut patch in patches {
            match &patch.action {
                PatchAction::Conflict {
                    prop: Prop::Map(key),
                } if patch.path.len() == 1
                    && let Ok(now) = self.text_obj(&RelativePath::new(key))
                    && before
                        .get(&RelativePath::new(key))
                        .is_some_and(|was| *was != now) =>
                {
                    switched.push((key.clone(), now.clone()));
                    patch.action = PatchAction::PutMap {
                        key: key.clone(),
                        value: (Value::Object(ObjType::Text), now),
                        conflict: true,
                    };
                }
                PatchAction::Conflict {
                    prop: Prop::Map(key),
                } if patch.path.len() == 1
                    && let Some(bytes) = self.visible_bytes(key) =>
                {
                    // The visible bytes changed hands without a put being reported.
                    patch.action = PatchAction::PutMap {
                        key: key.clone(),
                        value: (
                            Value::Scalar(Cow::Owned(ScalarValue::Bytes(bytes))),
                            ObjId::Root,
                        ),
                        conflict: true,
                    };
                }
                PatchAction::PutMap {
                    key,
                    value: (Value::Object(ObjType::Text), now),
                    ..
                } if patch.path.len() == 1 => switched.push((key.clone(), now.clone())),
                _ => {}
            }
            out.push(patch);
        }
        for (key, now) in switched {
            let is_edit_of_key = |patch: &Patch| {
                patch.path.len() == 2 && matches!(&patch.path[1].1, Prop::Map(k) if *k == key)
            };
            let Some(put_at) = out.iter().position(|patch| {
                matches!(&patch.action, PatchAction::PutMap { key: k, .. } if *k == key)
                    && patch.path.len() == 1
            }) else {
                continue;
            };
            let text = self.doc.text(&now).unwrap_or_default();
            let mut content = if text.is_empty() {
                None
            } else {
                let put = &out[put_at];
                let mut path = put.path.clone();
                path.push((put.obj.clone(), Prop::Map(key.clone())));
                Some(Patch {
                    obj: now,
                    path,
                    action: PatchAction::SpliceText {
                        index: 0,
                        value: ConcreteTextValue::new(&text, TextEncoding::UnicodeCodePoint),
                        marks: None,
                    },
                })
            };
            let mut rebuilt = vec![];
            for (i, patch) in out.into_iter().enumerate() {
                if is_edit_of_key(&patch) {
                    continue;
                }
                rebuilt.push(patch);
                if i == put_at {
                    rebuilt.extend(content.take());
                }
            }
            out = rebuilt;
        }
        out
    }

    #[must_use]
    pub fn generate_sync_message(
        &mut self,
        peer_state: &mut AutomergeSyncState,
    ) -> Option<AutomergeSyncMessage> {
        self.seal();
        // Automerge answers a request for specific changes all or nothing: when the peer asked
        // for one change this document lacks, no message is made at all, for as long as the
        // peer keeps asking. A peer asks every neighbor for every change it misses, so with a
        // missing change at each of two neighbors, neither would ever answer. Answer with the
        // asked changes that are here; the whole request stays for later messages.
        let asked = peer_state.their_need.clone();
        if let Some(need) = peer_state.their_need.as_mut() {
            need.retain(|hash| self.doc.get_change_meta_by_hash(hash).is_some());
        }
        let message = self.doc.sync().generate_sync_message(peer_state);
        peer_state.their_need = asked;
        message
    }

    /// Whether the peer has, or was sent on this connection, every change of the document. Walks
    /// only the changes that the peer is not known to have.
    #[must_use]
    pub fn all_sent(&mut self, peer_state: &AutomergeSyncState) -> bool {
        self.seal();
        let Some(their_heads) = &peer_state.their_heads else {
            return false;
        };
        let known = [their_heads.as_slice(), &peer_state.shared_heads].concat();
        self.doc
            .get_changes_meta(&known)
            .iter()
            .all(|change| peer_state.sent_hashes.contains(&change.hash))
    }

    pub fn apply_delta_to_doc(
        &mut self,
        delta: &TextDelta,
        file_path: &RelativePath,
    ) -> Result<()> {
        // Update Automerge document.
        let text_obj = self
            .text_obj(file_path)
            .expect("Couldn't get automerge text object, so not able to modify it");
        let Some(Content::String(text)) = self.current_file_content(file_path) else {
            bail!("File {file_path} not initialized before applying delta");
        };
        // Clone so that `self` is no longer borrowed.
        let text = text.clone();

        // TODO: Can we avoid/handle this panic, same as the one below?
        let ed_delta =
            EditorTextDelta::try_from_delta(delta.clone().insertions_inside(&text), &text)?;

        // From the end, so that a new text is inserted while the character before it is still
        // there, which `insertions_inside` chose to hold it in place.
        for op in ed_delta.0.iter().rev() {
            // TODO: Can we avoid/handle this panic, e.g. by undoing previous deltas of this set?
            let (start, length) = op.range.as_relative(&text)?;
            self.doc
                .splice_text(text_obj.clone(), start, length as isize, &op.replacement)
                .expect("Failed to splice Automerge text object");
        }

        // Update cached content.
        let Some(Content::String(old_text)) = self.files.get(file_path) else {
            bail!("Did not find text content in files cache at file_path");
        };
        let new_text = delta.apply_to(old_text)?;
        self.files
            .insert(file_path.clone(), Content::String(new_text));

        Ok(())
    }

    /// Peers whose documents have different ids must not merge them.
    #[must_use]
    pub fn history_id(&self) -> Option<String> {
        match self.current_file_content(&RelativePath::new(HISTORY_ID)) {
            // A peer controls these bytes; an empty value is not an id.
            Some(Content::Bytes(bytes)) => bytes
                .get(1..)
                .map(|id| String::from_utf8_lossy(id).into_owned()),
            _ => None,
        }
    }

    pub fn current_file_content(&self, file_path: &RelativePath) -> Option<&Content> {
        self.files.get(file_path)
    }

    // TODO: Refactor such that file_content_at can also return bytes (and get rid of get_bytes_at)
    pub fn file_content_at(
        &self,
        file_path: &RelativePath,
        heads: &[ChangeHash],
    ) -> Result<String> {
        self.text_obj_at(file_path, heads).map(|to| {
            self.doc
                .text_at(to, heads)
                .expect("Failed to get string from Automerge text object")
        })
    }

    /// Used to get the contents of a binary file at a specific state.
    pub fn get_bytes_at(&self, file_path: &RelativePath, heads: &[ChangeHash]) -> Result<Vec<u8>> {
        let file_map = self
            .top_level_map_obj("files")
            .expect("Failed to get files Map object");

        // If the content hasn't changed, don't write to the file. This prevents irrelevant watcher events.

        match self.doc.get_at(&file_map, file_path, heads) {
            Ok(Some((Value::Scalar(Cow::Owned(ScalarValue::Bytes(bytes))), _))) => Ok(bytes),
            Ok(Some((Value::Scalar(Cow::Borrowed(ScalarValue::Bytes(bytes))), _))) => {
                // TODO: Potentially memory-heavy operation. Figure out how to deal with Cows. Moo.
                Ok(bytes.clone())
            }
            _ => {
                bail!("Failed to provide contents of binary file at {file_path}");
            }
        }
    }

    // This function is used to integrate text that was changed while the daemon was offline.
    // We need to calculate the patches compared to the current CRDT content, and apply them.
    pub fn update_text(
        &mut self,
        desired_text: &str,
        file_path: &RelativePath,
    ) -> Option<TextDelta> {
        if self.text_obj(file_path).is_ok() {
            let Some(Content::String(current_text)) = self.current_file_content(file_path) else {
                panic!("Failed to get {file_path} text object");
            };

            let chunks = crate::types::kept_diff(current_text, desired_text);
            if let [] | [Chunk::Equal(_)] = chunks.as_slice() {
                return None;
            }

            let text_delta: TextDelta = chunks.into();
            info!("Detected change of {file_path}. Updating.");
            debug!("Full delta of this update: {text_delta}");
            self.apply_delta_to_doc(&text_delta, file_path).expect("Failed to apply delta to document while updating text. Probably the delta doesn't fit the document content.");

            self.files.insert(
                file_path.clone(),
                Content::String(String::from(desired_text)),
            );

            Some(text_delta)
        } else {
            // The file doesn't exist in the CRDT yet, so we need to initialize it.
            self.set_file(Content::String(desired_text.to_string()), file_path);
            None
        }
    }

    pub fn remove_file(&mut self, file_path: &RelativePath) {
        if !self.file_exists(file_path) {
            debug!("Failed to get {file_path} key object, so I can't remove it from the CRDT.");
            return;
        }

        if !is_internal(file_path) {
            info!("Removing {file_path} from the TeamTypeV history.");
        }

        // Remove from Automerge document.
        let file_map = self
            .top_level_map_obj("files")
            .expect("Failed to get files Map object");
        self.doc
            .delete(file_map, file_path)
            .expect("Failed to delete text object");

        // Remove from files cache.
        self.files.remove(file_path);
    }

    pub fn set_file(&mut self, content: Content, file_path: &RelativePath) {
        match content {
            Content::String(ref text) => {
                if !is_internal(file_path) {
                    info!("Initializing {file_path} in the TeamTypeV history.");
                }
                self.files
                    .insert(file_path.clone(), Content::String(text.clone()));

                // Now it should definitely work?
                let file_map = self
                    .top_level_map_obj("files")
                    .expect("Failed to get files Map object");

                let text_obj = self
                    .doc
                    .put_object(file_map, file_path, ObjType::Text)
                    .expect("Failed to initialize text object in Automerge document");
                self.doc
                    .splice_text(text_obj, 0, 0, text)
                    .expect("Failed to splice text into Automerge text object");
            }
            Content::Bytes(ref bytes) => {
                // If the content hasn't changed, don't write to the file. This prevents irrelevant watcher events.
                if let Some(Content::Bytes(current_bytes)) = self.current_file_content(file_path)
                    && current_bytes == bytes
                {
                    return;
                }

                // Update Automerge document.
                let file_map = self
                    .top_level_map_obj("files")
                    .expect("Failed to get files Map object");

                // If the file was not in the document before, log this.
                if !self.file_exists(file_path) && !is_internal(file_path) {
                    info!("Initializing binary {file_path} in the TeamTypeV history.");
                }

                self.doc
                    .put(file_map, file_path, bytes.clone())
                    .expect("Failed to initialize bytes object in Automerge document");
            }
        }
        // Update file cache.
        self.files.insert(file_path.clone(), content);
    }

    fn update_files(&mut self) {
        if let Ok(file_map) = self.top_level_map_obj("files") {
            for file_path in self.doc.keys(&file_map) {
                match self.doc.get(&file_map, &file_path) {
                    _ if RelativePath::try_new(&file_path).is_err() => {
                        warn!("Ignoring unsafe file name {file_path:?} in the document");
                    }
                    Ok(Some((Value::Object(ObjType::Text), text_obj))) => {
                        let string = self
                            .doc
                            .text(&text_obj)
                            .expect("Should be able to retrieve text");
                        self.files
                            .insert(RelativePath::new(&file_path), Content::String(string));
                    }
                    Ok(Some((Value::Scalar(Cow::Owned(ScalarValue::Bytes(bytes))), _))) => {
                        self.files
                            .insert(RelativePath::new(&file_path), Content::Bytes(bytes));
                    }
                    Ok(Some((Value::Scalar(Cow::Borrowed(ScalarValue::Bytes(bytes))), _))) => {
                        // TODO: Potentially memory-heavy operation. Figure out how to deal with Cows. Moo.
                        self.files
                            .insert(RelativePath::new(&file_path), Content::Bytes(bytes.clone()));
                    }
                    _ => {
                        // A peer can put anything under a key; only text and bytes are files.
                        warn!("Ignoring unsupported value at {file_path} in the document");
                    }
                }
            }
        }
    }

    fn top_level_map_obj(&self, name: &str) -> Result<ObjId> {
        let file_map = self.doc.get(automerge::ROOT, name);
        if let Ok(Some((Value::Object(ObjType::Map), file_map))) = file_map {
            Ok(file_map)
        } else {
            bail!("Automerge document doesn't have a {name} Map object")
        }
    }

    fn text_obj(&self, file_path: &RelativePath) -> Result<ObjId> {
        let file_map = self.top_level_map_obj("files")?;
        let text_obj = self
            .doc
            .get(file_map, file_path)
            .with_context(|| format!("Failed to get {file_path} key from Automerge document"))?;
        if let Some((Value::Object(ObjType::Text), text_obj)) = text_obj {
            Ok(text_obj)
        } else {
            bail!(
                "Automerge document doesn't have a {file_path} Text object, so I can't provide it"
            )
        }
    }

    /// For each character of the text: whether this document's actor made it, for what its editors, or
    /// programs here, typed. Looks at every character; 1 MB takes 150 ms (`cost_of_asking_the_document`).
    pub fn typed_here(&self, file_path: &RelativePath) -> Result<Vec<bool>> {
        let us = self.doc.get_actor();
        let characters = self.doc.list_range(self.text_obj(file_path)?, ..);
        Ok(characters
            .map(|it| matches!(it.id(), ObjId::Id(_, actor, _) if actor == *us))
            .collect())
    }

    /// What was typed and deleted since the document had these heads; `None` if it was no text then, or
    /// another one of this name.
    pub fn changes_since(
        &mut self,
        file_path: &RelativePath,
        heads: &[ChangeHash],
    ) -> Option<TextDelta> {
        let now = self.get_heads();
        let text = self.text_obj(file_path).ok()?;
        if !self.has_changes(heads) || self.text_obj_at(file_path, heads).ok()? != text {
            return None;
        }
        let patches = self.doc.diff_obj(&text, heads, &now, false).ok()?;
        let mut changes = TextDelta::default();
        // The place in the new text up to which `changes` reach.
        let mut done = 0;
        for patch in patches {
            match patch.action {
                PatchAction::SpliceText { index, value, .. } => {
                    changes.retain(index.checked_sub(done)?);
                    let value = value.make_string();
                    changes.insert(&value);
                    done = index + value.chars().count();
                }
                PatchAction::DeleteSeq { index, length } => {
                    changes.retain(index.checked_sub(done)?);
                    changes.delete(length);
                    done = index;
                }
                _ => {}
            }
        }
        let Some(Content::String(text)) = self.current_file_content(file_path) else {
            return None;
        };
        changes.retain(text.chars().count().checked_sub(done)?);
        Some(changes)
    }

    #[cfg(not(target_family = "wasm"))]
    /// The changes that take `content` to the file's shared text, if `content` with the edits of
    /// `ahead` is the file's text at `heads`: the edits, then what was typed since. `None` if this
    /// document does not have that version, or had another text then.
    pub fn since_version(
        &mut self,
        file_path: &RelativePath,
        content: &str,
        version: &crate::editor_protocol::Version,
    ) -> Option<Vec<TextDelta>> {
        let heads = (version.heads.iter())
            .map(|head| head.parse().ok())
            .collect::<Option<Vec<ChangeHash>>>()?;
        if !self.has_changes(&heads) {
            return None;
        }
        let mut text = content.to_string();
        let mut deltas = vec![];
        // The places of 1 edit are all in the text before it: from the end, they stay.
        for op in version.ahead.iter().flat_map(|edit| edit.0.iter().rev()) {
            let delta =
                TextDelta::try_from_ed_delta(EditorTextDelta(vec![op.clone()]), &text).ok()?;
            text = delta.apply_to(&text).ok()?;
            deltas.push(delta);
        }
        if self.file_content_at(file_path, &heads).ok()? != text {
            return None;
        }
        deltas.push(self.changes_since(file_path, &heads)?);
        Some(deltas)
    }

    fn text_obj_at(&self, file_path: &RelativePath, heads: &[ChangeHash]) -> Result<ObjId> {
        // I hope this one is always there...
        let file_map = self.top_level_map_obj("files")?;

        let text_obj = self
            .doc
            .get_at(file_map, file_path, heads)
            .with_context(|| format!("Failed to get {file_path} key from Automerge document"))?;
        if let Some((Value::Object(ObjType::Text), text_obj)) = text_obj {
            Ok(text_obj)
        } else {
            bail!(
                "Automerge document doesn't have a {file_path} Text object, so I can't provide it"
            )
        }
    }

    #[must_use]
    pub fn files(&self) -> Vec<RelativePath> {
        self.files.keys().map(Clone::clone).collect()
    }

    #[must_use]
    pub fn file_exists(&self, file_path: &RelativePath) -> bool {
        self.files.contains_key(file_path)
    }

    #[must_use]
    pub fn has_changes(&self, heads: &[ChangeHash]) -> bool {
        heads
            .iter()
            .all(|head| self.doc.get_change_by_hash(head).is_some())
    }

    pub fn get_heads(&mut self) -> Vec<ChangeHash> {
        self.seal();
        self.doc.get_heads()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::factories::*;

    /// All peers must start from the same first change: another one breaks compatibility with old
    /// clients.
    #[test]
    fn initial_document_has_one_change_and_empty_maps() -> Result<()> {
        let mut doc = AutoCommit::load(include_bytes!("initial_automerge_doc.bin"))?;
        assert_eq!(doc.get_heads().len(), 1);
        assert_eq!(doc.get_changes(&[]).len(), 1);
        assert_eq!(
            doc.keys(automerge::ROOT).collect::<Vec<_>>(),
            ["files", "states"]
        );
        for name in ["files", "states"] {
            let (value, map) = doc.get(automerge::ROOT, name)?.expect(name);
            assert_eq!(value, Value::Object(ObjType::Map));
            assert_eq!(doc.length(map), 0);
        }
        Ok(())
    }

    /// Only for a new breaking version of the document: `cargo test -p teamtypev --lib
    /// write_new_initial_document -- --ignored`, then commit the file.
    #[test]
    #[ignore = "replaces the tracked initial document, which breaks compatibility"]
    fn write_new_initial_document() -> Result<()> {
        let mut doc = AutoCommit::new();
        doc.put_object(automerge::ROOT, "files", ObjType::Map)?;
        doc.put_object(automerge::ROOT, "states", ObjType::Map)?;
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/initial_automerge_doc.bin");
        std::fs::write(path, doc.save())?;
        Ok(())
    }

    #[test]
    fn entries_the_daemon_keeps_for_itself_are_internal_and_user_files_are_not() {
        for internal in [
            ".teamtype/history",
            ".teamtype/base/f597d0b0a3f7cd36/6c6f63616c2e747874",
            ".teamtype/merged/1",
            &format!("{DISPLACED_PREFIX}00"),
        ] {
            assert!(is_internal(&RelativePath::new(internal)), "{internal}");
        }
        for file in [
            "notes.md",
            ".teamtypeignore",
            ".teamtypev-notes",
            "a/.teamtype",
        ] {
            assert!(!is_internal(&RelativePath::new(file)), "{file}");
        }
    }

    impl Document {
        fn assert_file_content(&self, file_path: &RelativePath, content: &str) {
            assert_eq!(
                self.current_file_content(file_path),
                Some(Content::String(content.to_string())).as_ref()
            );
        }
    }

    #[test]
    fn can_initialize_content() {
        let mut document = Document::default();
        let text = "To be or not to be, that is the question";
        let file = RelativePath::new("text");

        document.set_file(Content::String(text.to_string()), &file);

        document.assert_file_content(&file, text);
    }

    #[test]
    fn can_initialize_content_multifile() {
        let mut document = Document::default();

        let text = "To be or not to be, that is the question";
        let text2 = "2b||!2b, that is the question";

        let file1 = RelativePath::new("text");
        let file2 = RelativePath::new("text2");

        document.set_file(Content::String(text.to_string()), &file1);
        document.set_file(Content::String(text2.to_string()), &file2);

        document.assert_file_content(&file1, text);
        document.assert_file_content(&file2, text2);
    }

    #[test]
    fn retrieve_content_file_nonexistent_errs() {
        let document = Document::default();
        assert!(
            document
                .current_file_content(&RelativePath::new("text"))
                .is_none()
        );
    }

    fn apply_delta_to_doc_works(initial: &str, delta: &TextDelta, expected: &str) {
        let mut document = Document::default();
        let file = RelativePath::new("text");

        document.set_file(Content::String(initial.to_string()), &file);
        document.apply_delta_to_doc(delta, &file).unwrap();

        document.assert_file_content(&file, expected);
    }

    #[test]
    fn can_apply_delta_basic_insertion() {
        let delta = insert(0, "foobar");
        apply_delta_to_doc_works("", &delta, "foobar");
    }

    #[test]
    fn can_apply_delta_basic_deletion() {
        let delta = delete(3, 3);
        apply_delta_to_doc_works("foobar", &delta, "foo");
    }

    #[test]
    fn can_apply_delta_basic_replacement() {
        let delta = replace(1, 2, "uu");
        apply_delta_to_doc_works("foobar", &delta, "fuubar");
    }

    #[test]
    fn large_replacement_survives_reload() -> Result<()> {
        let mut document = Document::default();
        let file = RelativePath::new("memo.md");
        let old = "文🙂\n".repeat(4382);
        let new = "ab".repeat(6626);
        let original = format!("α{old}ω");
        document.set_file(Content::String(original.clone()), &file);
        let before = document.get_heads();
        document.apply_delta_to_doc(&replace(1, old.chars().count(), &new), &file)?;
        let after = document.get_heads();
        assert_eq!(document.doc.get_changes(&before).len(), 1);
        let reloaded = Document::try_load(&document.save())?;
        assert_eq!(reloaded.file_content_at(&file, &before)?, original);
        assert_eq!(reloaded.file_content_at(&file, &after)?, format!("α{new}ω"));
        Ok(())
    }

    #[test]
    fn can_apply_delta_multiple_ops() {
        let initial_text = "To be or not to be, that is the question";

        let mut delta = insert(3, "m");
        delta.delete(1); // "b"
        delta.retain(5); // "e or "
        delta.delete(4); // "not "
        delta.retain(3); // "to "
        delta.delete(2); // "be"
        delta.insert("you");

        apply_delta_to_doc_works(
            initial_text,
            &delta,
            "To me or to you, that is the question",
        );
    }

    #[test]
    fn apply_delta_only_changes_specified_file() {
        let mut document = Document::default();

        let file1 = RelativePath::new("text");
        let file2 = RelativePath::new("text2");

        document.set_file(Content::String(String::new()), &file1);
        document.set_file(Content::String(String::new()), &file2);

        let delta = insert(0, "foobar");
        document.apply_delta_to_doc(&delta, &file1).unwrap();

        document.assert_file_content(&file1, "foobar");
        document.assert_file_content(&file2, "");
    }

    /// Exchanges sync messages until both sides are idle; returns patches `b` received.
    ///
    /// Two documents that both hold a change waiting for a dependency that only a third document
    /// has ask each other for it forever, sending the same messages (Automerge's sync protocol
    /// has no way to say "I do not have it either"). A round that repeats the previous one
    /// without changing either document ends the exchange; the missing change arrives when one
    /// of them syncs with the document that has it. This is what made the randomized replay test
    /// hang in CI once in a few dozen runs (the documents' actor ids are random).
    fn sync(a: &mut Document, b: &mut Document) -> Vec<Patch> {
        let (mut sa, mut sb) = (AutomergeSyncState::new(), AutomergeSyncState::new());
        let mut received = vec![];
        let mut previous = None;
        let mut rounds = 0;
        loop {
            rounds += 1;
            assert!(rounds < 10_000, "sync did not settle");
            let (ma, mb) = (
                a.generate_sync_message(&mut sa),
                b.generate_sync_message(&mut sb),
            );
            if ma.is_none() && mb.is_none() {
                return received;
            }
            let round = (
                ma.as_ref().map(|m| m.clone().encode()),
                mb.as_ref().map(|m| m.clone().encode()),
                a.get_heads(),
                b.get_heads(),
            );
            if previous.as_ref() == Some(&round) {
                return received;
            }
            previous = Some(round);
            if let Some(m) = ma {
                received.extend(b.receive_sync_message_log_patches(m, &mut sb));
            }
            if let Some(m) = mb {
                let _ = a.receive_sync_message_log_patches(m, &mut sa);
            }
        }
    }

    /// Automerge drops what was typed into a text that someone else deletes at the same time.
    #[test]
    fn a_text_that_was_deleted_elsewhere_while_it_changed_is_told() {
        let file = RelativePath::new("file");
        // Who deletes it, whether it changes elsewhere, whether the deleter hears of that later,
        // but before it tells of the deletion.
        for (changes, is_heard_first) in [(false, false), (true, false), (true, true)] {
            let (mut a, mut b) = (Document::default(), Document::default());
            a.set_file(Content::String("one\n".into()), &file);
            sync(&mut a, &mut b);
            assert!(b.file_exists(&file));
            a.remove_file(&file);
            if changes {
                b.update_text("one\ntwo\n", &file);
            }
            if is_heard_first {
                let mut third = Document::default();
                sync(&mut b, &mut third);
                sync(&mut third, &mut a);
            }
            sync(&mut a, &mut b);
            assert!(!a.file_exists(&file) && !b.file_exists(&file));
            let mut lost = b.take_lost_texts();
            if changes {
                assert_eq!(lost.pop(), Some((file.clone(), "one\ntwo\n".into())));
            }
            assert_eq!(lost, []);
            assert_eq!(a.take_lost_texts(), []);
        }
    }

    #[test]
    fn remote_removal_is_not_a_concurrent_creation() {
        let file = RelativePath::new("mini.txt");
        let (mut a, mut b) = (Document::default(), Document::default());
        a.set_file(Content::String("keep".into()), &file);
        sync(&mut a, &mut b);
        b.remove_file(&file);
        sync(&mut a, &mut b);
        assert!(!a.file_exists(&file));
        assert_eq!(a.take_conflict_copies(), Vec::<RelativePath>::new());

        a.set_file(Content::String("first".into()), &file);
        b.set_file(Content::String("second".into()), &file);
        sync(&mut a, &mut b);
        let mut copies = a.take_conflict_copies();
        copies.extend(b.take_conflict_copies());
        assert_eq!(copies.len(), 1);
        for doc in [&a, &b] {
            assert!(doc.file_exists(&copies[0]));
            assert_ne!(
                doc.current_file_content(&file),
                doc.current_file_content(&copies[0])
            );
        }
    }

    /// One person replaces the start of a line while another adds a line above it. Which of the
    /// two texts comes first depends on random ids, so this is tried many times.
    #[test]
    fn a_line_added_above_stays_whole() {
        let file = RelativePath::new("file");
        for i in 0..40 {
            let (mut a, mut b) = (Document::default(), Document::default());
            a.set_file(Content::String("one\n- two\n".into()), &file);
            sync(&mut a, &mut b);
            let mut replaced = TextDelta::default();
            replaced.retain(4);
            // An editor's edit has the insertion first.
            if i % 2 == 0 {
                replaced.delete(1);
                replaced.insert("*");
            } else {
                replaced.insert("*");
                replaced.delete(1);
            }
            a.apply_delta_to_doc(&replaced, &file).unwrap();
            let mut added = TextDelta::default();
            added.retain(4);
            added.insert("new\n");
            b.apply_delta_to_doc(&added, &file).unwrap();
            sync(&mut a, &mut b);
            for doc in [&a, &b] {
                assert_eq!(
                    doc.current_file_content(&file).unwrap(),
                    &Content::String("one\nnew\n* two\n".into())
                );
            }
        }
    }

    /// One person replaces a word while another types right after it.
    #[test]
    fn text_added_right_after_a_replaced_word_stays_after_it() {
        let file = RelativePath::new("file");
        let mut wrong = vec![];
        for i in 0..40 {
            let (mut a, mut b) = (Document::default(), Document::default());
            a.set_file(Content::String("x = foo\ny\n".into()), &file);
            sync(&mut a, &mut b);
            let mut replaced = TextDelta::default();
            replaced.retain(4);
            if i % 2 == 0 {
                replaced.delete(3);
                replaced.insert("bar");
            } else {
                replaced.insert("bar");
                replaced.delete(3);
            }
            a.apply_delta_to_doc(&replaced, &file).unwrap();
            let mut added = TextDelta::default();
            added.retain(7);
            added.insert("\nhello");
            b.apply_delta_to_doc(&added, &file).unwrap();
            sync(&mut a, &mut b);
            let text = a.current_file_content(&file).unwrap().clone();
            if text != Content::String("x = bar\nhello\ny\n".into()) {
                wrong.push((i, format!("{text:?}")));
            }
        }
        assert!(
            wrong.is_empty(),
            "{} of 40 wrong: {:?}",
            wrong.len(),
            wrong.first()
        );
    }

    #[test]
    fn replaced_text_object_clears_stale_text() {
        let file = RelativePath::new("file");
        let (mut a, mut b) = (Document::default(), Document::default());
        a.set_file(Content::String("old".into()), &file);
        sync(&mut a, &mut b);
        a.remove_file(&file);
        assert!(a.update_text("new", &file).is_none());
        let patches = sync(&mut a, &mut b);
        b.assert_file_content(&file, "new");
        let mut editor = "old".to_owned();
        for effect in PatchEffect::from_crdt_patches(&patches) {
            match effect {
                PatchEffect::FileRemoval(_) => editor.clear(),
                PatchEffect::FileChange(d) => editor = d.delta.apply_to(&editor).unwrap(),
                PatchEffect::FileBytes(..) | PatchEffect::NoEffect => {}
            }
        }
        assert_eq!(editor, "new");
    }

    /// A peer can put any value under a `files` key. The daemon must not crash on it; the cache
    /// must keep equalling what a reload of the CRDT reads, and a file replaced by an
    /// unsupported value counts as removed.
    #[test]
    fn unsupported_values_from_peers_do_not_crash_and_keep_cache_equal_to_crdt() {
        let (mut a, mut b) = (Document::default(), Document::default());
        let keep = RelativePath::new("keep");
        let gone = RelativePath::new("gone");
        a.set_file(Content::String("t".into()), &keep);
        a.set_file(Content::String("old".into()), &gone);
        sync(&mut a, &mut b);
        b.assert_file_content(&gone, "old");

        let files = a.top_level_map_obj("files").unwrap();
        a.doc.put(&files, "gone", 7_i64).unwrap();
        a.doc.put(&files, "int", 5_i64).unwrap();
        a.doc.put_object(&files, "map", ObjType::Map).unwrap();
        let patches = sync(&mut a, &mut b);
        let effects = PatchEffect::from_crdt_patches(&patches);
        assert!(
            effects
                .iter()
                .any(|e| matches!(e, PatchEffect::FileRemoval(p) if *p == gone))
        );

        b.assert_file_content(&keep, "t");
        for name in ["gone", "int", "map"] {
            let path = RelativePath::new(name);
            assert_eq!(b.current_file_content(&path), None, "{name}");
            assert_cache_matches_crdt(&mut b, &path);
        }
    }

    /// Counters, their increments, and edits inside a nested map at `files/<name>` must not crash.
    #[test]
    fn counter_and_nested_map_edits_from_peers_do_not_crash() {
        let (mut a, mut b) = (Document::default(), Document::default());
        let keep = RelativePath::new("keep");
        a.set_file(Content::String("t".into()), &keep);
        sync(&mut a, &mut b);
        let files = a.top_level_map_obj("files").unwrap();
        a.doc.put(&files, "ctr", ScalarValue::counter(1)).unwrap();
        let map = a.doc.put_object(&files, "map", ObjType::Map).unwrap();
        let inner = a.doc.put_object(&map, "x", ObjType::Text).unwrap();
        a.doc.splice_text(&inner, 0, 0, "hi").unwrap();
        a.doc.put(&map, "y", 3_i64).unwrap();
        sync(&mut a, &mut b);
        a.doc.increment(&files, "ctr", 2).unwrap();
        a.doc.put(&map, "y", 4_i64).unwrap();
        a.doc.splice_text(&inner, 2, 0, "!").unwrap();
        let patches = sync(&mut a, &mut b);
        let _ = PatchEffect::from_crdt_patches(&patches);
        b.assert_file_content(&keep, "t");
        for name in ["ctr", "map"] {
            let path = RelativePath::new(name);
            assert_eq!(b.current_file_content(&path), None, "{name}");
            assert_cache_matches_crdt(&mut b, &path);
        }
    }

    /// Loading a document that holds an unsupported value must not crash either.
    #[test]
    fn loading_a_document_with_unsupported_values_skips_them() {
        let mut a = Document::default();
        a.set_file(Content::String("t".into()), &RelativePath::new("keep"));
        let files = a.top_level_map_obj("files").unwrap();
        a.doc.put(&files, "int", 5_i64).unwrap();
        let bytes = a.save();
        let loaded = Document::load(&bytes);
        assert_eq!(loaded.current_file_content(&RelativePath::new("int")), None);
        loaded.assert_file_content(&RelativePath::new("keep"), "t");
    }

    /// A peer asks every neighbor for every change it misses. Automerge alone makes no message
    /// while a request names a change the document lacks, so two neighbors that each had a part
    /// both stayed silent.
    #[test]
    fn a_request_for_changes_is_answered_with_the_ones_at_hand() {
        let mut document = Document::default();
        document.set_file(Content::String("text".into()), &RelativePath::new("file"));
        let unknown = ChangeHash([7; 32]);
        let asked: Vec<ChangeHash> = document.get_heads().into_iter().chain([unknown]).collect();
        let mut state = AutomergeSyncState::new();
        state.their_heads = Some(vec![]);
        state.their_have = Some(vec![]);
        state.their_need = Some(asked.clone());

        let message = document
            .generate_sync_message(&mut state)
            .expect("an answer");

        assert!(!message.changes.is_empty());
        // The whole request stands: what is missing now is sent once it is here.
        assert_eq!(state.their_need, Some(asked));
    }

    #[test]
    fn incremental_saves_skip_nothing_but_hold_a_peer_edit() {
        let file = RelativePath::new("f");
        let (mut a, mut b) = (Document::default(), Document::default());
        a.set_file(Content::String("one".into()), &file);
        sync(&mut a, &mut b);
        // `b` only reads along: its actor has no changes.
        let mut saved = b.save();
        assert_eq!(b.save_incremental(), Vec::<u8>::new());

        a.set_file(Content::String("one two".into()), &file);
        sync(&mut a, &mut b);
        saved.extend(b.save_incremental());
        assert_eq!(b.save_incremental(), Vec::<u8>::new());

        let mut reloaded = Document::load(&saved);
        reloaded.assert_file_content(&file, "one two");
        assert_eq!(reloaded.get_heads(), a.get_heads());
    }

    /// Automerge refuses a second, different change with the same actor and sequence number. A peer
    /// can send that; the daemon must ignore the message, not crash.
    #[test]
    fn refused_sync_message_is_an_error_not_a_crash_and_changes_nothing() {
        let actor = automerge::ActorId::random();
        let (mut a, mut b, mut c) = (
            Document::default(),
            Document::default(),
            Document::default(),
        );
        a.doc.set_actor(actor.clone());
        b.doc.set_actor(actor);
        a.set_file(Content::String("from a".into()), &RelativePath::new("f"));
        b.set_file(Content::String("from b".into()), &RelativePath::new("g"));
        sync(&mut a, &mut c);
        let before = c.save();

        let (mut sb, mut sc) = (AutomergeSyncState::new(), AutomergeSyncState::new());
        let mut refused = false;
        for _ in 0..10 {
            let (mb, mc) = (
                b.generate_sync_message(&mut sb),
                c.generate_sync_message(&mut sc),
            );
            if mb.is_none() && mc.is_none() {
                break;
            }
            if let Some(m) = mb {
                let state = sc.clone();
                if c.try_receive_sync_message_log_patches(m, &mut sc).is_err() {
                    refused = true;
                    assert_eq!(format!("{state:?}"), format!("{sc:?}"));
                    break;
                }
            }
            if let Some(m) = mc {
                let _ = b.try_receive_sync_message_log_patches(m, &mut sb);
            }
        }
        assert!(refused, "Automerge accepted the conflicting change");
        assert_eq!(c.save(), before);
        c.assert_file_content(&RelativePath::new("f"), "from a");
        assert_cache_matches_crdt(&mut c, &RelativePath::new("f"));
    }

    /// The cache must equal what the CRDT itself holds, which a reload reads without the cache.
    fn assert_cache_matches_crdt(document: &mut Document, file: &RelativePath) {
        let reloaded = Document::load(&document.save());
        assert_eq!(
            document.current_file_content(file),
            reloaded.current_file_content(file)
        );
    }

    fn from_hex(hex: &str) -> Vec<u8> {
        (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect()
    }

    /// Two peers delete and recreate the same file concurrently. A third peer that first learned
    /// of one new file receives the other's: Automerge reports the text of the object that lost
    /// the conflict, which is not visible. Applying it made the cache differ from the CRDT, so
    /// the daemon wrote the wrong text to disk and sent it to editors. The document and the sync
    /// message are recorded from a failing randomized run, because the conflict winner depends on
    /// the order of random actor ids.
    #[test]
    fn text_of_a_losing_concurrent_object_does_not_leak_into_cache() {
        let file = RelativePath::new("a");
        let before = from_hex(&[
            "856f4a83b8a93fce00c40304105a5c84bfe7686d4a70fb453f52c8d00710786b682fd7094c2084883c7c987890b61090",
            "6db396d90f5b03d8c442f10994899c10d3650676b65f9ed8754664fb8784d276021d57196e7727e3089b4ea6556c3664",
            "6ee26f7d583d56aa00cf20e8bfc6f68ae3e57393e18e213e64f5c212d1934b03ee7bc1b91cf7642313c7be96f81a2c7e",
            "ea0701080307130723024004430656020e01080208110a130b1525210a230b340242085609573280010b81011d83011d",
            "7f01020202007f037a0100017f017f7a02100f7f010206007f0005017b000100020106070002030110027f0300020301",
            "10047f2200067f0200010d02000100057c002060050c017f6f7d0566696c657306737461746573112e7465616d747970",
            "652f686973746f72790201610011020102027f0310027f0304017c1e7e01640d017f11051102007f010204110102007f",
            "970402001116ff31316564643164663434336334623333313566363861616364313635353935660a0a6f6e650a74776f",
            "0a74687265650a7803007f0103000d027e01000200660200020002000200020002000200020002000200020002000200",
            "64217200010001000100010001000100010001000100010001000100010205",
        ].concat());
        let message = from_hex(&[
            "43031d57196e7727e3089b4ea6556c36646ee26f7d583d56aa00cf20e8bfc6f68ae36582a9b6ced62794e688846c04f5",
            "1f4a779279daa5273c0f6f399e1642b50144ad24f4e6ac98a5dd282adb2e20060c9b7cea1eef2cb197212f5375551c96",
            "fd2d0001011d57196e7727e3089b4ea6556c36646ee26f7d583d56aa00cf20e8bfc6f68ae30a050a0716a26b004dd66a",
            "018404856f4a83dcbc7f3500f90304105a5c84bfe7686d4a70fb453f52c8d00710786b682fd7094c2084883c7c987890",
            "b610906db396d90f5b03d8c442f10994899c10d3650676b65f9ed8754664fb8784d276031d57196e7727e3089b4ea655",
            "6c36646ee26f7d583d56aa00cf20e8bfc6f68ae36582a9b6ced62794e688846c04f51f4a779279daa5273c0f6f399e16",
            "42b50144ad24f4e6ac98a5dd282adb2e20060c9b7cea1eef2cb197212f5375551c96fd2d070109030a13092302400443",
            "0856020e01090208110a130c1525210c230d340242085609573380010e81011e83011e7e010203007f0202037f010200",
            "0201027f7f017802100e01027e020108007f0007017f0003017d7e020308070002040110027e00030002040110040222",
            "00077f0200010d02000200067c002060050c017e6f007d0566696c657306737461746573112e7465616d747970652f68",
            "6973746f72790301610012020102027e000310027e000304017b1e007e01640d017e1100061202007f01030412010200",
            "7f970403001216ff31316564643164663434336334623333313566363861616364313635353935660a0a6f6e650a7477",
            "6f0a74687265650a787803007d01000102000d027f010200630003000200020002000200020002000200020002000200",
            "0200020002006321036f0001000100010001000100010001000100010001000100010001050704020284",
        ].concat());
        let mut observer = Document::load(&before);
        assert_cache_matches_crdt(&mut observer, &file);
        let message = AutomergeSyncMessage::decode(&message).unwrap();
        let _ = observer.receive_sync_message_log_patches(message, &mut AutomergeSyncState::new());
        assert_cache_matches_crdt(&mut observer, &file);
    }

    #[test]
    fn fuzz_cache_stays_in_step_with_crdt() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let file = RelativePath::new("file");
        for seed in 0..500u64 {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut docs: Vec<Document> =
                std::iter::repeat_with(Document::default).take(3).collect();
            let mut states = vec![vec![AutomergeSyncState::new(); 3]; 3];
            let mut wire: Vec<Vec<Vec<AutomergeSyncMessage>>> = vec![vec![vec![]; 3]; 3];
            let mut log = vec![];
            for _ in 0..25 {
                let p = rng.random_range(0..3);
                let q = rng.random_range(0..3);
                match rng.random_range(0..7) {
                    6 => {
                        if let Some(Content::String(t)) = docs[p].current_file_content(&file) {
                            let at = rng.random_range(0..=t.chars().count());
                            let mut d = TextDelta::default();
                            d.retain(at);
                            d.insert("z");
                            log.push(format!("{p}: insert z at {at}"));
                            docs[p].apply_delta_to_doc(&d, &file).unwrap();
                        }
                    }
                    0 => {
                        let t = ["", "x", "xx", "y"][rng.random_range(0..4)];
                        log.push(format!("{p}: update_text {t:?}"));
                        let _ = docs[p].update_text(t, &file);
                    }
                    1 => {
                        log.push(format!("{p}: remove"));
                        docs[p].remove_file(&file);
                    }
                    2 => {
                        let t = ["", "x", "xx", "y"][rng.random_range(0..4)];
                        log.push(format!("{p}: set_file {t:?}"));
                        docs[p].set_file(Content::String(t.into()), &file);
                    }
                    3 if p != q => {
                        if let Some(m) = docs[p].generate_sync_message(&mut states[p][q]) {
                            wire[p][q].push(m);
                        }
                    }
                    _ if p != q && !wire[p][q].is_empty() => {
                        let m = wire[p][q].remove(0);
                        log.push(format!("{q}: receive from {p}"));
                        let patches =
                            docs[q].receive_sync_message_log_patches(m, &mut states[q][p]);
                        if PatchEffect::from_crdt_patches(&patches)
                            .iter()
                            .any(|e| matches!(e, PatchEffect::FileRemoval(_)))
                            && !docs[q].file_exists(&file)
                            && rng.random_bool(0.5)
                        {
                            log.push(format!("{q}: bring back empty"));
                            docs[q].update_text("", &file);
                        }
                        let reloaded = Document::load(&docs[q].save());
                        assert_eq!(
                            docs[q].current_file_content(&file),
                            reloaded.current_file_content(&file),
                            "seed {seed}: {log:#?}"
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    /// Like `fuzz_cache_stays_in_step_with_crdt`, but also replays the effects of every received
    /// sync message into an editor the way `daemon.rs` does (`FileRemoval` clears the text the
    /// editor held, `FileChange` goes through `OTServer::apply_crdt_change`, `FileBytes` closes
    /// the editor), over text and bytes values, replacements, deletions, empty and non-ASCII
    /// text, with random delivery batching on three peers. After each receive, the cache equals
    /// a reload and an open editor holds exactly the CRDT text; at the end all peers converge.
    #[test]
    fn fuzz_editor_replay_ends_with_crdt_text() {
        use crate::ot::OTServer;
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let file = RelativePath::new("file");
        let texts = ["", "x", "xx", "héllo✓", "😀a", "same"];
        for seed in 0..1500u64 {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut docs: Vec<Document> =
                std::iter::repeat_with(Document::default).take(3).collect();
            let mut editors: Vec<Option<OTServer>> = vec![None, None, None];
            let mut states = vec![vec![AutomergeSyncState::new(); 3]; 3];
            let mut wire: Vec<Vec<Vec<AutomergeSyncMessage>>> = vec![vec![vec![]; 3]; 3];
            let mut log = vec![];
            for _ in 0..40 {
                let peer = rng.random_range(0..3);
                let other = rng.random_range(0..3);
                let txt = texts[rng.random_range(0..texts.len())];
                match rng.random_range(0..10) {
                    0 => {
                        log.push(format!("{peer}: update_text {txt:?}"));
                        editors[peer] = None;
                        let _ = docs[peer].update_text(txt, &file);
                    }
                    1 => {
                        log.push(format!("{peer}: remove"));
                        editors[peer] = None;
                        docs[peer].remove_file(&file);
                    }
                    2 | 3 => {
                        log.push(format!("{peer}: set_file {txt:?}"));
                        editors[peer] = None;
                        docs[peer].set_file(Content::String(txt.into()), &file);
                    }
                    4 => {
                        log.push(format!("{peer}: set_file bytes {}", txt.len()));
                        editors[peer] = None;
                        docs[peer].set_file(Content::Bytes(txt.as_bytes().to_vec()), &file);
                    }
                    5 => {
                        if let Some(Content::String(text)) = docs[peer].current_file_content(&file)
                        {
                            log.push(format!("{peer}: open editor on {text:?}"));
                            editors[peer] = Some(OTServer::new(text.clone()));
                        }
                    }
                    6 if peer != other => {
                        if let Some(msg) =
                            docs[peer].generate_sync_message(&mut states[peer][other])
                        {
                            wire[peer][other].push(msg);
                        }
                    }
                    _ if peer != other && !wire[peer][other].is_empty() => {
                        let msg = wire[peer][other].remove(0);
                        log.push(format!("{other}: receive from {peer}"));
                        let heads = docs[other].get_heads();
                        let patches = docs[other]
                            .receive_sync_message_log_patches(msg, &mut states[other][peer]);
                        let mut deltas = vec![];
                        for effect in PatchEffect::from_crdt_patches(&patches) {
                            match effect {
                                PatchEffect::FileChange(delta) if delta.file_path == file => {
                                    deltas.push(delta.delta);
                                }
                                PatchEffect::FileRemoval(_) if editors[other].is_some() => {
                                    deltas.clear();
                                    let before = docs[other]
                                        .file_content_at(&file, &heads)
                                        .unwrap_or_default();
                                    let mut delta = TextDelta::default();
                                    delta.delete(before.chars().count());
                                    deltas.push(delta);
                                    if !docs[other].file_exists(&file) {
                                        docs[other].update_text("", &file);
                                    }
                                }
                                PatchEffect::FileBytes(..) => editors[other] = None,
                                _ => {}
                            }
                        }
                        if let Some(ot) = &mut editors[other] {
                            for delta in &deltas {
                                ot.apply_crdt_change(delta)
                                    .unwrap_or_else(|e| panic!("seed {seed}: {e:#}: {log:#?}"));
                            }
                            assert_eq!(
                                docs[other].current_file_content(&file),
                                Some(&Content::String(ot.current_content().to_owned())),
                                "seed {seed}: editor differs from CRDT: {log:#?}"
                            );
                        }
                        let reloaded = Document::load(&docs[other].save());
                        assert_eq!(
                            docs[other].current_file_content(&file),
                            reloaded.current_file_content(&file),
                            "seed {seed}: cache differs from reload: {log:#?}"
                        );
                    }
                    _ => {}
                }
            }
            let mut all = Document::default();
            for delta in &mut docs {
                let _ = sync(delta, &mut all);
            }
            for delta in &mut docs {
                let _ = sync(delta, &mut all);
                let reloaded = Document::load(&delta.save());
                assert_eq!(
                    delta.current_file_content(&file),
                    reloaded.current_file_content(&file)
                );
                assert_eq!(
                    delta.current_file_content(&file),
                    all.current_file_content(&file)
                );
            }
        }
    }

    /// Delivery order and batching must not matter: the same set of changes, applied as one
    /// batch, one by one in a random order (Automerge queues changes whose dependencies are
    /// missing), or in random-sized batches, gives the same heads and the same file content,
    /// and the incrementally maintained cache equals what a reload reads from the CRDT.
    /// This exercises Automerge's convergence, which the proofs
    /// (`verification/automerge_proof`) model only abstractly.
    #[test]
    fn fuzz_batching_and_order_do_not_change_result() {
        use rand::{RngExt, SeedableRng, rngs::StdRng, seq::SliceRandom};
        let files = [RelativePath::new("a"), RelativePath::new("b")];
        for seed in 0..300u64 {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut docs: Vec<Document> =
                std::iter::repeat_with(Document::default).take(3).collect();
            for _ in 0..30 {
                let p = rng.random_range(0..3);
                let file = &files[rng.random_range(0..2)];
                let text = ["", "left", "xx", "right"][rng.random_range(0..4)];
                match rng.random_range(0..6) {
                    0 => docs[p].remove_file(file),
                    1 => docs[p].set_file(Content::String(text.into()), file),
                    2 => {
                        let q = rng.random_range(0..3);
                        if p != q {
                            let (mut left, mut right) = (
                                Document::load(&docs[q].save()),
                                Document::load(&docs[p].save()),
                            );
                            let _ = sync(&mut left, &mut right);
                            docs[p] = right;
                            docs[q] = left;
                        }
                    }
                    _ => {
                        let _ = docs[p].update_text(text, file);
                    }
                }
            }
            let mut all = Document::default();
            for d in &mut docs {
                let _ = sync(d, &mut all);
            }
            let changes: Vec<_> = all.doc.get_changes(&[]).into_iter().collect();
            let reference_heads = all.get_heads();
            let mut variants: Vec<Document> = vec![];
            // One batch.
            let mut batch = Document::default();
            batch.doc.apply_changes(changes.clone()).unwrap();
            variants.push(batch);
            // One by one, shuffled.
            let mut shuffled = Document::default();
            let mut order = changes.clone();
            order.shuffle(&mut rng);
            for c in order {
                shuffled.doc.apply_changes(vec![c]).unwrap();
            }
            variants.push(shuffled);
            // Random-sized batches of a shuffled order.
            let mut chunked = Document::default();
            let mut order = changes;
            order.shuffle(&mut rng);
            while !order.is_empty() {
                let n = rng.random_range(1..=order.len());
                let rest = order.split_off(n);
                chunked
                    .doc
                    .apply_changes(std::mem::replace(&mut order, rest))
                    .unwrap();
            }
            variants.push(chunked);
            for (i, v) in variants.iter_mut().enumerate() {
                assert_eq!(v.get_heads(), reference_heads, "seed {seed} variant {i}");
                let reloaded = Document::load(&v.save());
                let want = Document::load(&all.save());
                for f in &files {
                    assert_eq!(
                        reloaded.current_file_content(f),
                        want.current_file_content(f),
                        "seed {seed} variant {i} file {f}"
                    );
                }
            }
        }
    }

    /// Everything anyone ever typed stays readable in the history, even after a peer empties the
    /// file, and every version says who made it and when. Three peers append unique tokens, wipe
    /// the file, and sync at random.
    #[test]
    fn history_keeps_every_typed_token_after_wipes() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let file = RelativePath::new("a");
        let names = ["ann", "bo", "cy"];
        for seed in 0..200u64 {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut docs: Vec<Document> =
                std::iter::repeat_with(Document::default).take(3).collect();
            for (doc, name) in docs.iter_mut().zip(names) {
                doc.set_label(name);
            }
            docs[0].set_file(Content::String(String::new()), &file);
            for other in 1..3 {
                let (left, right) = docs.split_at_mut(other);
                let _ = sync(&mut left[0], &mut right[0]);
            }
            let mut typed = vec![];
            for step in 0..40u32 {
                let who = rng.random_range(0..3);
                match rng.random_range(0..6) {
                    0 => {
                        let _ = docs[who].update_text("", &file);
                    }
                    1 => {
                        let other = (who + 1 + rng.random_range(0..2)) % 3;
                        let (low, high) = (who.min(other), who.max(other));
                        let (left, right) = docs.split_at_mut(high);
                        let _ = sync(&mut left[low], &mut right[0]);
                    }
                    _ => {
                        let token = char::from_u32(0x4E00 + step * 3 + who as u32).unwrap();
                        let mut text = match docs[who].current_file_content(&file) {
                            Some(Content::String(t)) => t.clone(),
                            _ => String::new(),
                        };
                        text.push(token);
                        let _ = docs[who].update_text(&text, &file);
                        typed.push(token);
                    }
                }
                // The daemon saves after every edit before acknowledging it, which closes the change.
                let _ = docs[who].get_heads();
            }
            for _ in 0..2 {
                for (a, b) in [(0, 1), (1, 2), (0, 2)] {
                    let (left, right) = docs.split_at_mut(b);
                    let _ = sync(&mut left[a], &mut right[0]);
                }
            }
            for doc in &mut docs {
                let versions = doc.file_versions(&file);
                let all: String = versions.iter().filter_map(|v| v.text.clone()).collect();
                for token in &typed {
                    assert!(
                        all.contains(*token),
                        "seed {seed}: {token:?} is in no version"
                    );
                }
                for pair in versions.windows(2) {
                    assert!(pair[0].text != pair[1].text || pair[0].existed != pair[1].existed);
                }
                for version in versions.iter().filter(|v| v.existed) {
                    assert!(version.time.is_some(), "seed {seed}: a version has no time");
                    assert!(
                        version.who.as_deref().is_some_and(|w| names.contains(&w)),
                        "seed {seed}: unknown author {:?}",
                        version.who
                    );
                }
                let last = versions.last().expect("versions");
                assert_eq!(
                    last.text.as_deref(),
                    match doc.current_file_content(&file) {
                        Some(Content::String(t)) => Some(t.as_str()),
                        _ => None,
                    },
                    "seed {seed}: the last version is the current text"
                );
            }
        }
    }

    /// Three peers edit and exchange sync messages that stay in flight for a while. After the
    /// network drains and every pair syncs to quiescence, all peers hold the same heads and the
    /// same file content, and each peer's cache equals what a reload reads from its CRDT.
    #[test]
    fn fuzz_peers_converge_with_messages_in_flight() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let files = [RelativePath::new("a"), RelativePath::new("b")];
        for seed in 0..300u64 {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut docs: Vec<Document> =
                std::iter::repeat_with(Document::default).take(3).collect();
            let mut states = vec![vec![AutomergeSyncState::new(); 3]; 3];
            let mut wire: Vec<Vec<Vec<AutomergeSyncMessage>>> = vec![vec![vec![]; 3]; 3];
            for _ in 0..40 {
                let (from, to) = (rng.random_range(0..3), rng.random_range(0..3));
                let file = &files[rng.random_range(0..2)];
                let text = ["", "x", "xx", "y"][rng.random_range(0..4)];
                match rng.random_range(0..7) {
                    0 => docs[from].remove_file(file),
                    1 => docs[from].set_file(Content::String(text.into()), file),
                    2 => {
                        let _ = docs[from].update_text(text, file);
                    }
                    3 if from != to => {
                        if let Some(m) = docs[from].generate_sync_message(&mut states[from][to]) {
                            wire[from][to].push(m);
                        }
                    }
                    _ if from != to && !wire[from][to].is_empty() => {
                        let m = wire[from][to].remove(0);
                        let _ = docs[to].receive_sync_message_log_patches(m, &mut states[to][from]);
                    }
                    _ => {}
                }
            }
            // Drain what is in flight, then sync every pair repeatedly until nothing changes.
            for from in 0..3 {
                for to in 0..3 {
                    for m in std::mem::take(&mut wire[from][to]) {
                        let _ = docs[to].receive_sync_message_log_patches(m, &mut states[to][from]);
                    }
                }
            }
            for _ in 0..3 {
                for i in 0..3 {
                    for j in 0..3 {
                        if i != j {
                            let (low, high) = (i.min(j), i.max(j));
                            let (left, right) = docs.split_at_mut(high);
                            let _ = sync(&mut left[low], &mut right[0]);
                        }
                    }
                }
            }
            let heads: Vec<_> = docs.iter_mut().map(Document::get_heads).collect();
            assert_eq!(heads[0], heads[1], "seed {seed}");
            assert_eq!(heads[1], heads[2], "seed {seed}");
            for file in &files {
                let want = Document::load(&docs[0].save());
                for (n, doc) in docs.iter_mut().enumerate() {
                    assert_eq!(
                        doc.current_file_content(file),
                        want.current_file_content(file),
                        "seed {seed} peer {n} file {file}"
                    );
                    assert_cache_matches_crdt(doc, file);
                }
            }
        }
    }

    #[test]
    fn fuzz_cache_stays_in_step_with_crdt_with_binary_files() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let file = RelativePath::new("file");
        for seed in 0..2000u64 {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut docs: Vec<Document> =
                std::iter::repeat_with(Document::default).take(3).collect();
            let mut states = vec![vec![AutomergeSyncState::new(); 3]; 3];
            let mut wire: Vec<Vec<Vec<AutomergeSyncMessage>>> = vec![vec![vec![]; 3]; 3];
            let mut log = vec![];
            for _ in 0..25 {
                let p = rng.random_range(0..3);
                let q = rng.random_range(0..3);
                match rng.random_range(0..9) {
                    7 | 8 => {
                        let b: Vec<u8> = vec![[0xff, 1u8][rng.random_range(0..2)]];
                        log.push(format!("{p}: set_file bytes {b:?}"));
                        docs[p].set_file(Content::Bytes(b), &file);
                    }
                    6 => {
                        if let Some(Content::String(t)) = docs[p].current_file_content(&file) {
                            let at = rng.random_range(0..=t.chars().count());
                            let mut d = TextDelta::default();
                            d.retain(at);
                            d.insert("z");
                            log.push(format!("{p}: insert z at {at}"));
                            docs[p].apply_delta_to_doc(&d, &file).unwrap();
                        }
                    }
                    0 => {
                        let t = ["", "x", "xx", "y"][rng.random_range(0..4)];
                        log.push(format!("{p}: update_text {t:?}"));
                        let _ = docs[p].update_text(t, &file);
                    }
                    1 => {
                        log.push(format!("{p}: remove"));
                        docs[p].remove_file(&file);
                    }
                    2 => {
                        let t = ["", "x", "xx", "y"][rng.random_range(0..4)];
                        log.push(format!("{p}: set_file {t:?}"));
                        docs[p].set_file(Content::String(t.into()), &file);
                    }
                    3 if p != q => {
                        if let Some(m) = docs[p].generate_sync_message(&mut states[p][q]) {
                            wire[p][q].push(m);
                        }
                    }
                    _ if p != q && !wire[p][q].is_empty() => {
                        let m = wire[p][q].remove(0);
                        log.push(format!("{q}: receive from {p}"));
                        let patches =
                            docs[q].receive_sync_message_log_patches(m, &mut states[q][p]);
                        if PatchEffect::from_crdt_patches(&patches)
                            .iter()
                            .any(|e| matches!(e, PatchEffect::FileRemoval(_)))
                            && !docs[q].file_exists(&file)
                            && rng.random_bool(0.5)
                        {
                            log.push(format!("{q}: bring back empty"));
                            docs[q].update_text("", &file);
                        }
                        let reloaded = Document::load(&docs[q].save());
                        assert_eq!(
                            docs[q].current_file_content(&file),
                            reloaded.current_file_content(&file),
                            "seed {seed}: {log:#?}"
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    /// This set of tests has some documentation character to show to ourselves,
    /// what happens under the hood when sync'ing.
    mod automerge_interna {
        use super::*;

        #[test]
        fn test_generate_sync_message() {
            let mut document = Document::default();
            let mut state = AutomergeSyncState::new();
            assert!(document.generate_sync_message(&mut state).is_some());
            // Stops for now and waits for a response
            assert!(document.generate_sync_message(&mut state).is_none());

            document.set_file(Content::String(String::new()), &RelativePath::new("text"));
            // We have progressed our state, so update all peers about that.
            assert!(document.generate_sync_message(&mut state).is_some());
            // Again, stop, until peers tell us if they want more information.
            assert!(document.generate_sync_message(&mut state).is_none());
        }
    }

    #[test]
    fn torn_persisted_document_loads_its_intact_prefix() {
        let mut d = Document::default();
        d.set_file(Content::String("hello".into()), &RelativePath::new("a"));
        let mut bytes = d.save();
        d.set_file(Content::String("world".into()), &RelativePath::new("b"));
        bytes.extend(d.save_incremental());
        // A crash while appending leaves any prefix of the second chunk.
        for cut in 1..bytes.len() {
            let _ = Document::try_load(&bytes[..cut]);
        }
        let torn = Document::try_load(&bytes[..bytes.len() - 3]).expect("prefix loads");
        assert_eq!(
            torn.current_file_content(&RelativePath::new("a")),
            Some(&Content::String("hello".into()))
        );
        assert!(Document::try_load(b"garbage").is_err());
    }

    /// The daemon appends every change to its saved document. A crash while appending must cost
    /// the change being appended, not the ones appended before it.
    #[test]
    fn torn_persisted_document_keeps_the_changes_appended_before_the_torn_one() {
        let mut d = Document::default();
        d.set_file(Content::String("hello".into()), &RelativePath::new("a"));
        let mut bytes = d.save();
        d.set_file(Content::String("world".into()), &RelativePath::new("b"));
        bytes.extend(d.save_incremental());
        let intact = bytes.len();
        d.set_file(Content::String("lost".into()), &RelativePath::new("c"));
        bytes.extend(d.save_incremental());
        for cut in intact..bytes.len() {
            let torn = Document::try_load(&bytes[..cut]).expect("prefix loads");
            assert_eq!(
                torn.current_file_content(&RelativePath::new("b")),
                Some(&Content::String("world".into())),
                "cut at {cut} of {}",
                bytes.len()
            );
            assert_eq!(torn.current_file_content(&RelativePath::new("c")), None);
        }
    }
}
