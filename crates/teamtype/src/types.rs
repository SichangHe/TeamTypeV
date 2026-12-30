// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::{fmt, vec};

use anyhow::bail;
use anyhow::{Context, Error, Result};
use automerge::{
    ConcreteTextValue, ObjId, ObjType, Patch, PatchAction, Prop, ScalarValue, TextEncoding, Value,
};
use dissimilar::Chunk;
use operational_transform::{Operation, OperationSeq};
use serde::{Deserialize, Serialize};
use tracing::{debug, warn};

use crate::path::RelativePath;
use crate::position_core;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TextDelta(pub Vec<TextOp>);

impl fmt::Display for TextDelta {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let op_strings: Vec<String> = self.0.iter().map(|op| format!("{op}")).collect();
        write!(f, "[{}]", op_strings.join(", "))
    }
}

impl TextDelta {
    pub fn apply_to(&self, text: &str) -> Result<String> {
        let chars: Vec<char> = text.chars().collect();
        let mut pos = 0;
        let mut result = String::new();

        for op in &self.0 {
            match op {
                TextOp::Retain(n) => {
                    if pos + n > chars.len() {
                        bail!("Retain past end of string");
                    }
                    result.extend(&chars[pos..pos + n]);
                    pos += n;
                }
                TextOp::Insert(s) => {
                    result.push_str(s);
                }
                TextOp::Delete(n) => {
                    if pos + n > chars.len() {
                        bail!("Delete past end of string");
                    }
                    pos += n;
                }
            }
        }

        // Keep remaining characters.
        result.extend(&chars[pos..]);
        Ok(result)
    }
}

impl IntoIterator for TextDelta {
    type IntoIter = vec::IntoIter<Self::Item>;
    type Item = TextOp;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TextOp {
    Retain(usize),
    Insert(String),
    Delete(usize),
}

impl fmt::Display for TextOp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Retain(n) => write!(f, "{n}"),
            Self::Insert(str) => write!(f, "\"{str}\""),
            Self::Delete(n) => write!(f, "-{n}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EditorTextDelta(pub Vec<EditorTextOp>);

impl IntoIterator for EditorTextDelta {
    type IntoIter = vec::IntoIter<Self::Item>;
    type Item = EditorTextOp;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RevisionedEditorTextDelta {
    pub revision: usize,
    pub delta: EditorTextDelta,
}

impl RevisionedEditorTextDelta {
    #[must_use]
    pub fn new(revision: usize, delta: EditorTextDelta) -> Self {
        Self { revision, delta }
    }
}

/// When doing OT, many `TextDelta`s need a revision metadata, to see whether they apply.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RevisionedTextDelta {
    pub revision: usize,
    pub delta: TextDelta,
}

impl RevisionedTextDelta {
    #[must_use]
    pub fn new(revision: usize, delta: TextDelta) -> Self {
        Self { revision, delta }
    }

    pub fn try_from_rev_ed_delta(
        rev_ed_delta: RevisionedEditorTextDelta,
        content: &str,
    ) -> Result<Self> {
        Ok(Self::new(
            rev_ed_delta.revision,
            TextDelta::try_from_ed_delta(rev_ed_delta.delta, content)?,
        ))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileTextDelta {
    pub file_path: RelativePath,
    pub delta: TextDelta,
}

impl FileTextDelta {
    #[must_use]
    pub fn new(file_path: RelativePath, delta: TextDelta) -> Self {
        Self { file_path, delta }
    }
}

pub type CursorId = String;

#[derive(Serialize, Deserialize, PartialEq, Eq, Clone, Debug)]
pub struct CursorState {
    pub name: Option<String>,
    pub file_path: RelativePath,
    pub ranges: Vec<Range>,
}

#[derive(Serialize, Deserialize, PartialEq, Eq, Clone, Debug)]
pub struct EphemeralMessage {
    pub cursor_id: CursorId,
    pub sequence_number: usize,
    pub cursor_state: CursorState,
}

#[derive(Debug)]
pub enum PatchEffect {
    FileChange(FileTextDelta),
    FileRemoval(RelativePath),
    /// Emitted when a binary file's content is set.
    FileBytes(RelativePath, Vec<u8>),
    NoEffect,
}

impl PatchEffect {
    /// The effect of one patch. Patches come from peers, so a shape we do not support must not
    /// crash the daemon: a value we cannot represent at `files/<name>` counts as the file no
    /// longer existing (the cache cannot hold it either); any other unsupported shape is ignored.
    /// `Document` uses this too, so cache and effects always agree.
    pub fn from_patch(patch: &Patch) -> Self {
        match Self::try_from(patch) {
            Ok(effect) => effect,
            Err(e) => {
                if let ([(_, Prop::Map(files))], PatchAction::PutMap { key, .. }) =
                    (patch.path.as_slice(), &patch.action)
                    && files == "files"
                {
                    warn!(
                        "Peer put an unsupported value at {key}; treating the file as removed: {e:#}"
                    );
                    RelativePath::try_new(key).map_or(Self::NoEffect, Self::FileRemoval)
                } else {
                    warn!("Ignoring unsupported patch from peer: {e:#}");
                    Self::NoEffect
                }
            }
        }
    }

    pub fn from_crdt_patches(patches: &[Patch]) -> Vec<Self> {
        patches.iter().map(Self::from_patch).collect()
    }
}

/// These messages are "internally" passed between the components that the daemon consists of -
/// namely, the connected editors and the CRDT document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComponentMessage {
    Open {
        file_path: RelativePath,
        content: String,
    },
    Close {
        file_path: RelativePath,
    },
    Edit {
        file_path: RelativePath,
        delta: TextDelta,
    },
    Cursor {
        cursor_id: CursorId,
        cursor_state: CursorState,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EditorTextOp {
    pub range: Range,
    pub replacement: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

impl Range {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.start == self.end
    }

    #[must_use]
    pub fn is_forward(&self) -> bool {
        (self.start.line < self.end.line)
            || (self.start.line == self.end.line && self.start.character <= self.end.character)
    }

    pub fn as_relative(&self, content: &str) -> Result<(usize, usize)> {
        let start_offset = self
            .start
            .try_to_offset(content)
            .context("Provided content is too short to compute start offset")?;
        let end_offset = self
            .end
            .try_to_offset(content)
            .context("Provided content is too short to compute end offset")?;
        if self.is_forward() {
            Ok((start_offset, end_offset - start_offset))
        } else {
            Ok((end_offset, start_offset - end_offset))
        }
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Position {
    pub line: usize,
    pub character: usize,
}

/// Line-start table of `content` (lines end at `\n` only) and its length in chars, as
/// `position_core` expects.
fn line_starts(content: &str) -> (Vec<usize>, usize) {
    let mut starts = vec![0];
    let mut total = 0;
    for c in content.chars() {
        total += 1;
        if c == '\n' {
            starts.push(total);
        }
    }
    (starts, total)
}

impl Position {
    /// The conversion logic lives in the verified `position_core`.
    pub(crate) fn try_from_offset(full_offset: usize, content: &str) -> Result<Self> {
        let (starts, total) = line_starts(content);
        let Some((line, character)) = position_core::from_offset(&starts, total, full_offset)
        else {
            bail!("Offset {full_offset} is past the end of the content ({total} chars)")
        };
        Ok(Self { line, character })
    }

    pub(crate) fn try_to_offset(&self, content: &str) -> Result<usize> {
        let (starts, total) = line_starts(content);
        // Ropey is built without its `cr_lines` and `unicode_lines` features, so a line ends
        // at `\n` only, as in every editor. Every line except the last ends with that one
        // character; `position_core` excludes it so a column cannot alias the next line's start.
        if self.line >= starts.len() {
            bail!("Position is referencing a line that doesn't exist in the content")
        }
        let Some(offset) = position_core::to_offset(&starts, total, self.line, self.character)
        else {
            bail!("Position is referencing a character that doesn't exist in the given line")
        };
        Ok(offset)
    }
}

/// Used to encapsulate our understanding of an OT change
impl TextDelta {
    pub fn retain(&mut self, n: usize) {
        if n != 0 {
            self.0.push(TextOp::Retain(n));
        }
    }

    pub fn insert(&mut self, s: &str) {
        if !s.is_empty() {
            self.0.push(TextOp::Insert(s.to_string()));
        }
    }

    pub fn delete(&mut self, n: usize) {
        if n != 0 {
            self.0.push(TextOp::Delete(n));
        }
    }

    /// The same change of `content`, with each new text placed after the first character it
    /// replaces. There it stays apart from what somebody else adds before or after the old text at
    /// the same time: at an end of the old text, the two could swap places. A single character has
    /// only ends: a new line start stays with its line, and elsewhere what is typed next comes
    /// after.
    #[must_use]
    pub fn insertions_inside(self, content: &str) -> Self {
        let mut inside = Self::default();
        let mut position = 0;
        for op in self.0 {
            position += match &op {
                TextOp::Retain(n) | TextOp::Delete(n) => *n,
                TextOp::Insert(_) => 0,
            };
            match (inside.0.pop(), op) {
                (Some(TextOp::Insert(text)), TextOp::Delete(n))
                | (Some(TextOp::Delete(n)), TextOp::Insert(text)) => {
                    let n_before = if n > 1 || starts_line(content, position - n) {
                        n.min(1)
                    } else {
                        0
                    };
                    inside.delete(n_before);
                    inside.insert(&text);
                    inside.delete(n - n_before);
                }
                (last, op) => {
                    inside.0.extend(last);
                    inside.0.push(op);
                }
            }
        }
        inside
    }

    /// # Errors
    ///
    /// Will return an error if the composition of the deltas fails.
    #[must_use]
    pub fn compose(self, other: Self) -> Self {
        let mut my_op_seq: OperationSeq = self.into();
        let other_op_seq: OperationSeq = other.into();
        if my_op_seq.target_len() < other_op_seq.base_len() {
            my_op_seq.retain((other_op_seq.base_len() - my_op_seq.target_len()) as u64);
        }
        my_op_seq
            .compose(&other_op_seq)
            .expect("Composition of deltas failed. Lengths messed up?")
            .into()
    }

    //fn transform(&mut self, other: Self) -> Self;
    // +some way of looking into the data
    // +invert?
    // +transform_position?
}

// TODO: This feels like it should go into another file, close to where Document handles writing to
// the Automerge document. Both places need to know about our chosen structure.
impl TryFrom<&Patch> for PatchEffect {
    type Error = Error;

    fn try_from(patch: &Patch) -> Result<Self, Self::Error> {
        fn file_path_from_path_default(path: &[(ObjId, Prop)]) -> Result<RelativePath, Error> {
            if path.len() != 2 {
                bail!("Unexpected path in Automerge patch, length is not 2");
            }
            let (_obj_id, prop) = &path[1];
            if let Prop::Map(file_path) = prop {
                return RelativePath::try_new(file_path);
            }
            bail!("Unexpected path in Automerge patch: Prop is not a map")
        }

        if patch.path.is_empty() {
            return match &patch.action {
                PatchAction::PutMap { key, .. } => {
                    if key == "files" {
                        Ok(Self::NoEffect)
                    } else {
                        bail!("Path is empty and action is PutMap, but key is not 'files'")
                    }
                }
                other_action => bail!("Unsupported patch action for empty path: {other_action}"),
            };
        }

        match &patch.path[0] {
            (_, Prop::Map(key)) if key == "files" => {
                if patch.path.len() == 1 {
                    match &patch.action {
                        PatchAction::PutMap {
                            key,
                            conflict,
                            value,
                        } => {
                            // This action happens when a new file is created.

                            let relative_path = RelativePath::try_new(key)?;

                            match value {
                                (Value::Object(ObjType::Text), _) => {
                                    if *conflict {
                                        warn!(
                                            "Resolved conflict for file {relative_path} by overwriting your version."
                                        );
                                    }
                                    // A new text object replaces any previous content of this
                                    // path, so receivers must clear it; later patches fill it.
                                    // The removal also creates the (possibly empty) file on disk.
                                    Ok(Self::FileRemoval(relative_path))
                                }
                                (Value::Scalar(scalar), _)
                                    if matches!(scalar.as_ref(), ScalarValue::Bytes(_)) =>
                                {
                                    let ScalarValue::Bytes(bytes) = scalar.as_ref() else {
                                        unreachable!()
                                    };
                                    Ok(Self::FileBytes(relative_path, bytes.clone()))
                                }
                                _ => bail!("Unexpected value in path {relative_path}"),
                            }
                        }
                        PatchAction::DeleteMap { key } => {
                            // This action happens when a file is deleted.
                            debug!("Got file removal from patch: {key}");
                            Ok(Self::FileRemoval(RelativePath::try_new(key)?))
                        }
                        PatchAction::Conflict { prop } => {
                            // This can happen when both sides create the same file.
                            match prop {
                                Prop::Map(file_name) => {
                                    // We assume that conflict resolution works the way, that the
                                    // side that gets the PatchAction is the one that "wins".
                                    warn!(
                                        "Conflict for file '{file_name}' resolved. Taking your version."
                                    );
                                    Ok(Self::NoEffect)
                                }
                                Prop::Seq(seq) => {
                                    bail!("Got a Seq-type prop as a conflict, expected Map: {seq}")
                                }
                            }
                        }
                        other_action => {
                            bail!("Unsupported patch action for path 'files': {other_action}")
                        }
                    }
                } else if patch.path.len() == 2 {
                    let mut delta = TextDelta::default();
                    match &patch.action {
                        PatchAction::SpliceText { index, value, .. } => {
                            delta.retain(*index);
                            delta.insert(&value.make_string());
                            Ok(Self::FileChange(FileTextDelta::new(
                                file_path_from_path_default(&patch.path)?,
                                delta,
                            )))
                        }
                        PatchAction::DeleteSeq { index, length } => {
                            delta.retain(*index);
                            delta.delete(*length);
                            Ok(Self::FileChange(FileTextDelta::new(
                                file_path_from_path_default(&patch.path)?,
                                delta,
                            )))
                        }
                        other_action => {
                            bail!("Unsupported patch action for path 'files/*': {other_action}")
                        }
                    }
                } else {
                    bail!(
                        "Unexpected path action for path 'files/**', expected it to be of length 1 or 2"
                    )
                }
            }
            (_, _) => {
                bail!("Unexpected path in Automerge patch, expected it to begin with 'files'")
            }
        }
    }
}

impl From<TextDelta> for Vec<PatchAction> {
    fn from(delta: TextDelta) -> Self {
        let mut patch_actions = vec![];
        let mut position = 0;
        for op in delta {
            match op {
                TextOp::Retain(n) => {
                    position += n;
                }
                TextOp::Insert(s) => {
                    patch_actions.push(PatchAction::SpliceText {
                        index: position,
                        value: ConcreteTextValue::new(&s, TextEncoding::UnicodeCodePoint),
                        marks: None,
                    });
                    // TODO: Can we avoid calculating this length?
                    position += s.chars().count();
                }
                TextOp::Delete(n) => {
                    patch_actions.push(PatchAction::DeleteSeq {
                        index: position,
                        length: n,
                    });
                }
            }
        }
        patch_actions
    }
}

impl From<OperationSeq> for TextDelta {
    fn from(op_seq: OperationSeq) -> Self {
        let mut delta = Self::default();
        for op in op_seq.ops() {
            match op {
                Operation::Retain(n) => {
                    delta.retain(*n as usize);
                }
                Operation::Insert(s) => {
                    delta.insert(s);
                }
                Operation::Delete(n) => {
                    delta.delete(*n as usize);
                }
            }
        }
        delta
    }
}

impl From<TextDelta> for OperationSeq {
    fn from(delta: TextDelta) -> Self {
        let mut op_seq = Self::default();
        for op in delta {
            match op {
                TextOp::Retain(n) => {
                    op_seq.retain(n as u64);
                }
                TextOp::Insert(s) => {
                    op_seq.insert(&s);
                }
                TextOp::Delete(n) => {
                    op_seq.delete(n as u64);
                }
            }
        }
        op_seq
    }
}

impl TextDelta {
    /// # Errors
    ///
    /// Fails if the delta contains multiple operations or does not fit `content`.
    pub fn try_from_ed_delta(ed_delta: EditorTextDelta, content: &str) -> Result<Self> {
        let mut delta = Self::default();
        // TODO: add support, when needed
        if ed_delta.0.len() > 1 {
            bail!("We don't yet support EditorTextDelta with multiple operations.");
        }
        for ed_op in ed_delta {
            let mut delta_step = Self::default();
            if ed_op.range.is_empty() {
                if !ed_op.replacement.is_empty() {
                    // insert
                    delta_step.retain(ed_op.range.start.try_to_offset(content)?);
                    delta_step.insert(&ed_op.replacement);
                }
            } else {
                // delete or replace
                let (position, length) = ed_op.range.as_relative(content)?;
                delta_step.retain(position);
                delta_step.delete(length);
                if !ed_op.replacement.is_empty() {
                    // replace
                    delta_step.insert(&ed_op.replacement);
                }
            }
            delta = delta.compose(delta_step);
        }
        Ok(delta)
    }
}

impl TextDelta {
    /// The same change of `content`, but for a replacement of several lines by several lines without
    /// what both have.
    ///
    /// Editors report one range from the first to the last change: when a formatter rewrites a file,
    /// or two lines were typed before the daemon answered `open`. What others did to the lines
    /// between at the same time would be undone.
    #[must_use]
    pub fn only_changed_lines(self, content: &str) -> Self {
        let (start, n_deleted, inserted) = match &self.0[..] {
            [TextOp::Delete(n), TextOp::Insert(text)]
            | [TextOp::Insert(text), TextOp::Delete(n)] => (0, *n, text),
            [
                TextOp::Retain(start),
                TextOp::Delete(n),
                TextOp::Insert(text),
            ]
            | [
                TextOp::Retain(start),
                TextOp::Insert(text),
                TextOp::Delete(n),
            ] => (*start, *n, text),
            _ => return self,
        };
        let byte_at = |n_chars: usize| {
            content
                .char_indices()
                .map(|(at, _)| at)
                .chain([content.len()])
                .nth(n_chars)
        };
        let (Some(from), Some(to)) = (byte_at(start), byte_at(start + n_deleted)) else {
            return self;
        };
        let deleted = &content[from..to];
        if !deleted.contains('\n') || !inserted.contains('\n') {
            return self;
        }
        let chunks = checked_diff(deleted, inserted);
        if !keeps_words_or_line(&chunks, from == 0 || content[..from].ends_with('\n')) {
            return self;
        }
        let around = |text| (!str::is_empty(text)).then_some(Chunk::Equal(text));
        let mut delta: Self = around(&content[..from])
            .into_iter()
            .chain(chunks)
            .chain(around(&content[to..]))
            .collect::<Vec<_>>()
            .into();
        if let Some(TextOp::Retain(_)) = delta.0.last() {
            delta.0.pop();
        }
        delta
    }

    /// The same insertion or deletion as whole lines of `content`, if it can be described so; any
    /// other change as it is. Both give the same text.
    ///
    /// For a change found by comparing two texts, which skips what both start with: without the
    /// first of the lines `\item A` and `\item B`, that finds a deletion of `A⏎\item `. A line
    /// that somebody else adds between the two at the same time would end up inside the second.
    /// Not for a change that an editor reports: that names the characters the person changed.
    #[must_use]
    pub fn whole_lines(self, content: &str) -> Self {
        let (start, change) = match &self.0[..] {
            [change] => (0, change),
            [TextOp::Retain(start), change] => (*start, change),
            _ => return self,
        };
        let chars: Vec<char> = content.chars().collect();
        // What the block can move over to the right starts at `after`.
        let (block, after): (Vec<char>, usize) = match change {
            TextOp::Insert(text) => (text.chars().collect(), start),
            TextOp::Delete(n) if start + n <= chars.len() => {
                (chars[start..start + n].to_vec(), start + n)
            }
            _ => return self,
        };
        if start > chars.len() || !block.contains(&'\n') {
            return self;
        }
        // Moving left over a character is possible if it is also the last one of the block, which
        // then becomes its first; moving right the other way round.
        let n_left = (0..block.len())
            .take_while(|n| *n == 0 || (*n <= start && chars[start - n] == block[block.len() - n]))
            .find(|n| {
                block[block.len() - 1 - n] == '\n' && (*n == start || chars[start - n - 1] == '\n')
            });
        let n_right = || {
            (1..=block.len())
                .take_while(|n| chars.get(after + n - 1) == Some(&block[n - 1]))
                .find(|n| block[n - 1] == '\n')
        };
        let (start, n_rotated) = match n_left {
            Some(0) => return self,
            Some(n) => (start - n, block.len() - n),
            // Not for a deletion: if the line break it moves over is deleted by somebody else at
            // the same time, that would delete one more.
            None => match n_right().filter(|_| matches!(change, TextOp::Insert(_))) {
                Some(n) => (start + n, n),
                None => return self,
            },
        };
        let mut moved = Self::default();
        moved.retain(start);
        if let TextOp::Delete(n) = change {
            moved.delete(*n);
        } else {
            let (first, last) = block.split_at(n_rotated);
            moved.insert(&last.iter().chain(first).collect::<String>());
        }
        moved
    }
}

/// Whether the character number `position` of `content` is the first of its line.
fn starts_line(content: &str, position: usize) -> bool {
    position == 0 || content.chars().nth(position - 1) == Some('\n')
}

/// Whether a line stays in a change of several lines, or only its spaces change. Else it is one
/// change: a line break that both texts have by chance could be deleted by somebody else, and what
/// was typed would lose it.
fn keeps_words_or_line(chunks: &[Chunk<'_>], at_line_start: bool) -> bool {
    let (mut old_at_start, mut new_at_start) = (at_line_start, at_line_start);
    let mut only_spaces = true;
    let mut keeps_word = false;
    for chunk in chunks {
        match chunk {
            Chunk::Equal(text) => {
                for line in text.split_inclusive('\n') {
                    let is_blank = line.trim().is_empty();
                    if old_at_start && new_at_start && line.ends_with('\n') && !is_blank {
                        return true;
                    }
                    keeps_word |= !is_blank;
                    old_at_start = line.ends_with('\n');
                    new_at_start = old_at_start;
                }
            }
            Chunk::Delete(text) => {
                only_spaces &= text.trim().is_empty();
                old_at_start = text.ends_with('\n');
            }
            Chunk::Insert(text) => {
                only_spaces &= text.trim().is_empty();
                new_at_start = text.ends_with('\n');
            }
        }
    }
    only_spaces && keeps_word
}

/// Most separate changes that one edit is split into, and most work for them: each costs time in
/// proportion to the whole text, about 0.1 s for 750 KB. Thousands of changes, as from a formatter
/// in a big file, stopped the daemon for minutes.
const MAX_PIECES: usize = 500;
/// Changes multiplied by the characters of the text: about 3 s.
const MAX_PIECES_WORK: usize = 20_000_000;

/// The script as at most `n_max` changes, each with the number of characters kept before it, the
/// number deleted and the text inserted. The shortest texts between changes become part of them.
fn pieces(chunks: &[Chunk<'_>], n_max: usize) -> Vec<(usize, usize, String)> {
    let mut all: Vec<(String, usize, String)> = vec![];
    for chunk in chunks {
        let starts_piece = all
            .last()
            .is_none_or(|(_, n_deleted, inserted)| *n_deleted > 0 || !inserted.is_empty());
        if matches!(chunk, Chunk::Equal(_)) && starts_piece || all.is_empty() {
            all.push((String::new(), 0, String::new()));
        }
        let Some((kept, n_deleted, inserted)) = all.last_mut() else {
            continue;
        };
        match chunk {
            Chunk::Equal(text) => kept.push_str(text),
            Chunk::Delete(text) => *n_deleted += text.chars().count(),
            Chunk::Insert(text) => inserted.push_str(text),
        }
    }
    let mut longest_kept: Vec<usize> = (0..all.len()).collect();
    longest_kept.sort_by_key(|&i| std::cmp::Reverse(all[i].0.chars().count()));
    let mut is_apart = vec![false; all.len()];
    for &i in longest_kept.iter().take(n_max) {
        is_apart[i] = true;
    }
    let mut pieces: Vec<(usize, usize, String)> = vec![];
    for ((kept, n_deleted, inserted), is_apart) in all.into_iter().zip(is_apart) {
        let n_kept = kept.chars().count();
        match pieces.last_mut() {
            Some(last) if !is_apart && (n_deleted > 0 || !inserted.is_empty()) => {
                last.1 += n_kept + n_deleted;
                last.2.push_str(&kept);
                last.2.push_str(&inserted);
            }
            _ => pieces.push((n_kept, n_deleted, inserted)),
        }
    }
    pieces
}

/// Whether `chunks` is an edit script from `a` to `b`: equal and deleted chunks read `a` in order,
/// equal and inserted chunks read `b` in order, and both are consumed completely. With it, applying
/// the script to `a` gives exactly `b` (proved in `daemon_proof/diff_proof.rs`).
#[must_use]
pub fn chunks_reconstruct(chunks: &[Chunk<'_>], old: &str, new: &str) -> bool {
    let (mut rest_a, mut rest_b) = (old, new);
    for chunk in chunks {
        match chunk {
            Chunk::Equal(s) => {
                let (Some(left), Some(right)) = (rest_a.strip_prefix(s), rest_b.strip_prefix(s))
                else {
                    return false;
                };
                (rest_a, rest_b) = (left, right);
            }
            Chunk::Delete(s) => {
                let Some(left) = rest_a.strip_prefix(s) else {
                    return false;
                };
                rest_a = left;
            }
            Chunk::Insert(s) => {
                let Some(right) = rest_b.strip_prefix(s) else {
                    return false;
                };
                rest_b = right;
            }
        }
    }
    rest_a.is_empty() && rest_b.is_empty()
}

/// Characters of a text with their byte offsets.
type Indexed = Vec<(usize, char)>;

/// Largest table for which `char_diff` and `pair_lines` run, in characters or lines of both texts
/// multiplied: 16 or 64 MiB.
const EXACT_DIFF_CELLS: usize = 4_000_000;
/// Most work that `pair_lines` does to find similar lines, in characters of both texts multiplied:
/// a fraction of a second.
const SIMILAR_LINES_CELLS: usize = 64_000_000;

/// The script by whole lines (`line_diff`), or by characters if only spaces and line breaks differ,
/// as in a paragraph that was wrapped anew.
///
/// Characters alone match letters of unrelated lines: the change from one set of lines to another
/// becomes cuts in the middle of lines. Lines that a person typed at the same time (say before
/// the daemon was back) then landed inside other lines.
///
/// But one change at one place, in lines of which most stays, is what happened: a line cut in two is not
/// another line and a new one.
fn exact_diff<'a>(a: &'a str, b: &'a str) -> Vec<Chunk<'a>> {
    let mut words = b.chars().filter(|c| !c.is_whitespace());
    let same_words = a
        .chars()
        .filter(|c| !c.is_whitespace())
        .all(|c| words.next() == Some(c))
        && words.next().is_none();
    if same_words {
        return space_diff(a, b);
    }
    let by_lines = line_diff(a, b);
    let count = |chunks: &[Chunk], is_counted: fn(&Chunk) -> bool| -> usize {
        let counted = chunks.iter().filter(|chunk| is_counted(chunk));
        counted
            .map(|chunk| match chunk {
                Chunk::Equal(text) | Chunk::Delete(text) | Chunk::Insert(text) => text.len(),
            })
            .sum()
    };
    let is_change = |chunk: &Chunk| !matches!(chunk, Chunk::Equal(_));
    let at_one_place = one_change(a, b);
    let start = match at_one_place[..] {
        [Chunk::Equal(start), ..] => start.rfind('\n').map_or(0, |at| at + 1),
        _ => 0,
    };
    let end = match at_one_place[..] {
        [.., Chunk::Equal(end)] => a.len() - end.len() + end.find('\n').unwrap_or(end.len()),
        _ => a.len(),
    };
    let n_deleted = count(&at_one_place, |chunk| matches!(chunk, Chunk::Delete(_)));
    let stays = 2 * n_deleted <= end - start;
    let only_deletes = !at_one_place.iter().any(|it| matches!(it, Chunk::Insert(_)));
    let size = |chunks: &[Chunk]| (count(chunks, is_change), chunks.len());
    if (stays || only_deletes) && size(&at_one_place) < size(&by_lines) {
        at_one_place
    } else {
        by_lines
    }
}

/// The script that replaces what is between the common start and the common end.
fn one_change<'a>(a: &'a str, b: &'a str) -> Vec<Chunk<'a>> {
    let n_equal = |(x, _): (char, char)| x.len_utf8();
    let is_equal = |(x, y): &(char, char)| x == y;
    let start = a.chars().zip(b.chars()).take_while(is_equal);
    let (start, a) = a.split_at(start.map(n_equal).sum());
    let b = &b[start.len()..];
    let end = a.chars().rev().zip(b.chars().rev()).take_while(is_equal);
    let end: usize = end.map(n_equal).sum();
    let (a, end) = a.split_at(a.len() - end);
    let b = &b[..b.len() - end.len()];
    let chunks = [
        Chunk::Equal(start),
        Chunk::Delete(a),
        Chunk::Insert(b),
        Chunk::Equal(end),
    ];
    let is_some = |chunk: &Chunk| {
        !matches!(
            chunk,
            Chunk::Equal("") | Chunk::Delete("") | Chunk::Insert("")
        )
    };
    chunks.into_iter().filter(is_some).collect()
}

/// The script between two texts that differ only in spaces and line breaks. It keeps as many line
/// breaks as it can: what others type on an empty line at the same time must stay on that line.
fn space_diff<'a>(a: &'a str, b: &'a str) -> Vec<Chunk<'a>> {
    let mut chunks = vec![];
    let (mut a, mut b) = (a, b);
    while !a.is_empty() || !b.is_empty() {
        let (a_word, b_word) = (a.trim_start(), b.trim_start());
        let (a_spaces, b_spaces) = (&a[..a.len() - a_word.len()], &b[..b.len() - b_word.len()]);
        diff_spaces(a_spaces, b_spaces, &mut chunks);
        let n_equal: usize = a_word
            .chars()
            .zip(b_word.chars())
            .take_while(|(x, y)| x == y && !x.is_whitespace())
            .map(|(x, _)| x.len_utf8())
            .sum();
        chunks.push(Chunk::Equal(&a_word[..n_equal]));
        (a, b) = (&a_word[n_equal..], &b_word[n_equal..]);
    }
    chunks.retain(|chunk| {
        !matches!(
            chunk,
            Chunk::Equal("") | Chunk::Delete("") | Chunk::Insert("")
        )
    });
    chunks
}

/// The script between the spaces and line breaks before a word: line by line, and the lines that
/// only one side has are deleted or inserted whole.
fn diff_spaces<'a>(mut a: &'a str, mut b: &'a str, chunks: &mut Vec<Chunk<'a>>) {
    let within_line = |x: &'a str, y: &'a str, chunks: &mut Vec<Chunk<'a>>| {
        let n_equal: usize = x
            .chars()
            .zip(y.chars())
            .take_while(|(x, y)| x == y)
            .map(|(x, _)| x.len_utf8())
            .sum();
        chunks.push(Chunk::Equal(&x[..n_equal]));
        chunks.push(Chunk::Delete(&x[n_equal..]));
        chunks.push(Chunk::Insert(&y[n_equal..]));
    };
    while let (Some(x), Some(y)) = (a.find('\n'), b.find('\n')) {
        within_line(&a[..x], &b[..y], chunks);
        chunks.push(Chunk::Equal(&a[x..=x]));
        (a, b) = (&a[x + 1..], &b[y + 1..]);
    }
    let last_line = |text: &str| text.rfind('\n').map_or(0, |at| at + 1);
    let ((a_lines, a), (b_lines, b)) = (a.split_at(last_line(a)), b.split_at(last_line(b)));
    chunks.push(Chunk::Delete(a_lines));
    chunks.push(Chunk::Insert(b_lines));
    within_line(a, b, chunks);
}

/// Whether two lists of lines are small enough for `pair_lines`.
fn can_pair(old: &[&str], new: &[&str]) -> bool {
    let n_bytes = |lines: &[&str]| lines.iter().map(|line| line.len()).sum::<usize>();
    let single = old.len() == 1 && new.len() == 1;
    single
        || (old.len().saturating_mul(new.len() + 1) <= EXACT_DIFF_CELLS
            && n_bytes(old).saturating_mul(n_bytes(new)) <= SIMILAR_LINES_CELLS)
}

/// The script that keeps equal lines, changes similar lines by `char_diff`, and deletes and
/// inserts the others whole.
fn line_diff<'a>(a: &'a str, b: &'a str) -> Vec<Chunk<'a>> {
    let (old, new): (Vec<&str>, Vec<&str>) = (
        a.split_inclusive('\n').collect(),
        b.split_inclusive('\n').collect(),
    );
    let n_start = old.iter().zip(&new).take_while(|(x, y)| x == y).count();
    let n_end = old[n_start..]
        .iter()
        .rev()
        .zip(new[n_start..].iter().rev())
        .take_while(|(x, y)| x == y)
        .count();
    let (old_mid, new_mid) = (
        &old[n_start..old.len() - n_end],
        &new[n_start..new.len() - n_end],
    );
    let mut chunks: Vec<Chunk> = old[..n_start].iter().map(|x| Chunk::Equal(x)).collect();
    if can_pair(old_mid, new_mid) {
        chunks.extend(pair_lines(old_mid, new_mid));
    } else {
        // Much differs: equal lines first, and similar ones only between two equal ones.
        let by_lines = similar::TextDiff::configure()
            .algorithm(similar::Algorithm::Patience)
            .timeout(std::time::Duration::from_secs(1))
            .diff_slices(old_mid, new_mid);
        for op in by_lines.ops() {
            let (old, new) = (&old_mid[op.old_range()], &new_mid[op.new_range()]);
            if op.tag() == similar::DiffTag::Equal {
                chunks.extend(old.iter().map(|x| Chunk::Equal(x)));
            } else if can_pair(old, new) {
                chunks.extend(pair_lines(old, new));
            } else {
                chunks.extend(old.iter().map(|x| Chunk::Delete(x)));
                chunks.extend(new.iter().map(|x| Chunk::Insert(x)));
            }
        }
    }
    chunks.extend(old[old.len() - n_end..].iter().map(|x| Chunk::Equal(x)));
    chunks
}

/// The script between two lists of lines that, of all ways to pair the lines in order, takes one
/// that keeps most characters.
fn pair_lines<'a>(old: &[&'a str], new: &[&'a str]) -> Vec<Chunk<'a>> {
    let refine = |x: &'a str, y: &'a str| char_diff(x, y).unwrap_or_else(|| dissimilar::diff(x, y));
    let only_pair = old.len() == 1 && new.len() == 1;
    // Characters kept by a pair, 0 for lines that are not similar. Equal lines count more, so
    // that no two pairs of similar lines replace one of equal lines.
    let kept = |x: &'a str, y: &'a str| -> usize {
        let (n_old, n_new) = (x.chars().count(), y.chars().count());
        if x == y {
            return 2 * n_old + 1;
        }
        let longer = n_old.max(n_new);
        if !only_pair && 2 * n_old.min(n_new) < longer {
            return 0;
        }
        let chunks = refine(x, y);
        let n_equal: usize = chunks
            .iter()
            .map(|chunk| match chunk {
                Chunk::Equal(text) => text.chars().count(),
                _ => 0,
            })
            .sum();
        // A line that somebody inserts above at the same time can land between a replaced start
        // and the rest. So with another start, only a line that is nearly the same is the same.
        let replaces_start = matches!(
            chunks[..],
            [Chunk::Delete(_), Chunk::Insert(_), ..] | [Chunk::Insert(_), Chunk::Delete(_), ..]
        ) && x.ends_with('\n')
            && y.ends_with('\n');
        let is_similar = if replaces_start {
            4 * n_equal >= 3 * longer
        } else {
            only_pair || 2 * n_equal >= longer
        };
        if is_similar { n_equal } else { 0 }
    };
    let width = new.len() + 1;
    let weights: Vec<usize> = old
        .iter()
        .flat_map(|x| new.iter().map(|y| kept(x, y)))
        .collect();
    let weight = |i: usize, j: usize| weights[i * new.len() + j];
    let mut table = vec![0; (old.len() + 1) * width];
    for i in (0..old.len()).rev() {
        for j in (0..new.len()).rev() {
            let paired = match weight(i, j) {
                0 => 0,
                kept => kept + table[(i + 1) * width + j + 1],
            };
            table[i * width + j] = paired
                .max(table[(i + 1) * width + j])
                .max(table[i * width + j + 1]);
        }
    }
    let mut chunks = vec![];
    let (mut i, mut j) = (0, 0);
    while i < old.len() || j < new.len() {
        let best = table[i * width + j];
        if i < old.len()
            && j < new.len()
            && weight(i, j) > 0
            && best == weight(i, j) + table[(i + 1) * width + j + 1]
        {
            if old[i] == new[j] {
                chunks.push(Chunk::Equal(old[i]));
            } else {
                chunks.extend(refine(old[i], new[j]));
            }
            i += 1;
            j += 1;
        } else if i < old.len() && (j == new.len() || best == table[(i + 1) * width + j]) {
            chunks.push(Chunk::Delete(old[i]));
            i += 1;
        } else {
            chunks.push(Chunk::Insert(new[j]));
            j += 1;
        }
    }
    chunks
}

/// The script that keeps a longest common subsequence of characters: it inserts exactly the
/// characters of `b` that `a` lacks, and deletes exactly those of `a` that `b` lacks.
/// `dissimilar::diff` replaces a stretch with another to read well, repeating characters that
/// are in both texts; a merge of two edits that applies such a script duplicates them. Common
/// start and end are cut off first, so an edit in a long text costs only the size of the edit.
/// `None` if the texts differ too much in the middle for the table.
#[expect(clippy::many_single_char_names)]
fn char_diff<'a>(a: &'a str, b: &'a str) -> Option<Vec<Chunk<'a>>> {
    let start = a
        .chars()
        .zip(b.chars())
        .take_while(|(x, y)| x == y)
        .map(|(x, _)| x.len_utf8())
        .sum::<usize>();
    let (a_rest, b_rest) = (&a[start..], &b[start..]);
    let end = a_rest
        .chars()
        .rev()
        .zip(b_rest.chars().rev())
        .take_while(|(x, y)| x == y)
        .map(|(x, _)| x.len_utf8())
        .sum::<usize>();
    let (a_mid, b_mid) = (&a_rest[..a_rest.len() - end], &b_rest[..b_rest.len() - end]);
    let (x, y): (Indexed, Indexed) = (
        a_mid.char_indices().collect(),
        b_mid.char_indices().collect(),
    );
    if x.len().saturating_mul(y.len()) > EXACT_DIFF_CELLS {
        return None;
    }
    let width = y.len() + 1;
    let mut table = vec![0u32; (x.len() + 1) * width];
    for i in (0..x.len()).rev() {
        for j in (0..y.len()).rev() {
            table[i * width + j] = if x[i].1 == y[j].1 {
                table[(i + 1) * width + j + 1] + 1
            } else {
                table[(i + 1) * width + j].max(table[i * width + j + 1])
            };
        }
    }
    let end_of = |chars: &[(usize, char)], text: &str, at: usize| {
        chars.get(at).map_or(text.len(), |(offset, _)| *offset)
    };
    // Runs of (kind, from, to) in the middle texts; kind 0 equal, 1 delete, 2 insert.
    let mut runs: Vec<(u8, usize, usize)> = vec![];
    let mut push = |kind: u8, from: usize, to: usize| match runs.last_mut() {
        Some((last, _, last_to)) if *last == kind && *last_to == from => *last_to = to,
        _ => runs.push((kind, from, to)),
    };
    let (mut i, mut j) = (0, 0);
    while i < x.len() || j < y.len() {
        if i < x.len() && j < y.len() && x[i].1 == y[j].1 {
            push(0, i, i + 1);
            i += 1;
            j += 1;
        } else if i < x.len()
            && (j == y.len() || table[(i + 1) * width + j] >= table[i * width + j + 1])
        {
            push(1, i, i + 1);
            i += 1;
        } else {
            push(2, j, j + 1);
            j += 1;
        }
    }
    let mut chunks = vec![];
    if start > 0 {
        chunks.push(Chunk::Equal(&a[..start]));
    }
    let (mut i_at, mut j_at) = (0, 0);
    for (kind, from, to) in runs {
        let len = to - from;
        match kind {
            0 => {
                let (lo, hi) = (end_of(&x, a_mid, i_at), end_of(&x, a_mid, i_at + len));
                chunks.push(Chunk::Equal(&a_mid[lo..hi]));
                i_at += len;
                j_at += len;
            }
            1 => {
                let (lo, hi) = (end_of(&x, a_mid, i_at), end_of(&x, a_mid, i_at + len));
                chunks.push(Chunk::Delete(&a_mid[lo..hi]));
                i_at += len;
            }
            _ => {
                let (lo, hi) = (end_of(&y, b_mid, j_at), end_of(&y, b_mid, j_at + len));
                chunks.push(Chunk::Insert(&b_mid[lo..hi]));
                j_at += len;
            }
        }
    }
    if end > 0 {
        chunks.push(Chunk::Equal(&a_rest[a_rest.len() - end..]));
    }
    Some(chunks)
}

/// The script for a text `b` that others made from `a`, to be merged with changes made to `a`
/// meanwhile: what one of those deletes must stay deleted, and what one of those adds to a word
/// must not be cut off it. So it keeps the words that both have, whole, and in the stretches
/// between them every character that both have. `checked_diff` replaces whole lines that it finds
/// too different, which brings back what was deleted in them.
#[must_use]
pub fn kept_diff<'a>(a: &'a str, b: &'a str) -> Vec<Chunk<'a>> {
    words_diff(a, b)
        .filter(|chunks| chunks_reconstruct(chunks, a, b))
        .unwrap_or_else(|| checked_diff(a, b))
}

/// The words that both texts have, each with the white space after it, chosen for the most
/// characters; a word that holds the other counts too, as one that was typed into does.
/// `char_diff` for the pairs and between them. `None` if there are too many words for the table.
fn words_diff<'a>(a: &'a str, b: &'a str) -> Option<Vec<Chunk<'a>>> {
    let words =
        |text: &'a str| -> Vec<&'a str> { text.split_inclusive(char::is_whitespace).collect() };
    let (old_words, new_words) = (words(a), words(b));
    // Words equal at the start and the end need no table.
    let n_start = old_words
        .iter()
        .zip(&new_words)
        .take_while(|(a, b)| a == b)
        .count();
    let n_end = (old_words[n_start..].iter().rev())
        .zip(new_words[n_start..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let (old_mid, new_mid) = (
        &old_words[n_start..old_words.len() - n_end],
        &new_words[n_start..new_words.len() - n_end],
    );
    if old_mid.len().saturating_mul(new_mid.len()) > EXACT_DIFF_CELLS {
        return None;
    }
    let weight = |a: &str, b: &str| {
        let (a_stem, b_stem) = (a.trim_end(), b.trim_end());
        if a == b {
            2 * a.len() + 1
        } else if !a_stem.is_empty() && !b_stem.is_empty() {
            let is_typed_on = a_stem.contains(b_stem) || b_stem.contains(a_stem);
            usize::from(is_typed_on) * 2 * a_stem.len().min(b_stem.len())
        } else {
            0
        }
    };
    let width = new_mid.len() + 1;
    let mut table = vec![0; (old_mid.len() + 1) * width];
    for in_old in (0..old_mid.len()).rev() {
        for in_new in (0..new_mid.len()).rev() {
            let skipped =
                table[(in_old + 1) * width + in_new].max(table[in_old * width + in_new + 1]);
            table[in_old * width + in_new] = match weight(old_mid[in_old], new_mid[in_new]) {
                0 => skipped,
                weight => skipped.max(table[(in_old + 1) * width + in_new + 1] + weight),
            };
        }
    }
    let mut chunks: Vec<Chunk<'a>> = old_words[..n_start]
        .iter()
        .map(|w| Chunk::Equal(w))
        .collect();
    // Where the stretch without a pair starts, in words and in bytes.
    let n_bytes = |words: &[&str]| words.iter().map(|w| w.len()).sum::<usize>();
    let (mut in_old, mut in_new) = (0, 0);
    let (mut a_at, mut b_at) = (
        n_bytes(&old_words[..n_start]),
        n_bytes(&new_words[..n_start]),
    );
    let (mut a_from, mut b_from) = (a_at, b_at);
    while in_old < old_mid.len() || in_new < new_mid.len() {
        let best = table[in_old * width + in_new];
        let paired = (in_old < old_mid.len() && in_new < new_mid.len())
            .then(|| weight(old_mid[in_old], new_mid[in_new]))
            .filter(|w| *w > 0 && best == w + table[(in_old + 1) * width + in_new + 1]);
        if paired.is_some() {
            between_words(&a[a_from..a_at], &b[b_from..b_at], &mut chunks)?;
            between_words(old_mid[in_old], new_mid[in_new], &mut chunks)?;
            a_at += old_mid[in_old].len();
            b_at += new_mid[in_new].len();
            (a_from, b_from) = (a_at, b_at);
            in_old += 1;
            in_new += 1;
        } else if in_old < old_mid.len()
            && (in_new == new_mid.len() || best == table[(in_old + 1) * width + in_new])
        {
            a_at += old_mid[in_old].len();
            in_old += 1;
        } else {
            b_at += new_mid[in_new].len();
            in_new += 1;
        }
    }
    let a_end = a.len() - n_bytes(&old_words[old_words.len() - n_end..]);
    let b_end = b.len() - n_bytes(&new_words[new_words.len() - n_end..]);
    between_words(&a[a_from..a_end], &b[b_from..b_end], &mut chunks)?;
    chunks.extend(
        old_words[old_words.len() - n_end..]
            .iter()
            .map(|w| Chunk::Equal(w)),
    );
    Some(chunks)
}

fn between_words<'a>(a: &'a str, b: &'a str, chunks: &mut Vec<Chunk<'a>>) -> Option<()> {
    match (a.is_empty(), b.is_empty()) {
        _ if a == b => chunks.extend((!a.is_empty()).then_some(Chunk::Equal(a))),
        (false, true) => chunks.push(Chunk::Delete(a)),
        (true, false) => chunks.push(Chunk::Insert(b)),
        _ => chunks.extend(char_diff(a, b)?),
    }
    Some(())
}

/// The script of `exact_diff` with its result checked: equal texts give no edit (a lone `Equal` chunk), and
/// a script that does not turn `a` into `b` is replaced by delete-all then insert-all. Callers
/// apply the script with `expect`; this makes a faulty diff cost a larger edit instead of a crash or a
/// corrupted shared text.
#[must_use]
pub fn checked_diff<'a>(a: &'a str, b: &'a str) -> Vec<Chunk<'a>> {
    if a == b {
        return if a.is_empty() {
            vec![]
        } else {
            vec![Chunk::Equal(a)]
        };
    }
    let chunks = exact_diff(a, b);
    if chunks_reconstruct(&chunks, a, b) {
        return chunks;
    }
    warn!(
        "The diff returned a script that does not turn the old text into the new one; replacing the whole text."
    );
    [Chunk::Delete(a), Chunk::Insert(b)]
        .into_iter()
        .filter(|chunk| !matches!(chunk, Chunk::Delete("") | Chunk::Insert("")))
        .collect()
}

impl From<Vec<Chunk<'_>>> for TextDelta {
    fn from(chunks: Vec<Chunk>) -> Self {
        let n_chars: usize = chunks
            .iter()
            .map(|chunk| match chunk {
                Chunk::Equal(text) | Chunk::Delete(text) => text.chars().count(),
                Chunk::Insert(_) => 0,
            })
            .sum();
        let n_max = (MAX_PIECES_WORK / n_chars.max(1)).clamp(1, MAX_PIECES);
        let mut delta = Self::default();
        for (n_kept, n_deleted, inserted) in pieces(&chunks, n_max) {
            delta.retain(n_kept);
            delta.delete(n_deleted);
            delta.insert(&inserted);
        }
        delta
    }
}

impl EditorTextDelta {
    pub fn try_from_delta(delta: TextDelta, content: &str) -> Result<Self> {
        let mut editor_ops = vec![];
        let mut position = 0;
        for op in delta {
            match op {
                TextOp::Retain(n) => position += n,
                TextOp::Delete(n) => {
                    editor_ops.push(EditorTextOp {
                        range: Range {
                            start: Position::try_from_offset(position, content)?,
                            end: Position::try_from_offset(position + n, content)?,
                        },
                        replacement: String::new(),
                    });
                    position += n;
                }
                TextOp::Insert(s) => {
                    editor_ops.push(EditorTextOp {
                        range: Range {
                            start: Position::try_from_offset(position, content)?,
                            end: Position::try_from_offset(position, content)?,
                        },
                        replacement: s,
                    });
                }
            }
        }

        Ok(Self(editor_ops))
    }
}

pub mod factories {
    use super::{
        EditorTextDelta, EditorTextOp, Position, Range, RevisionedEditorTextDelta,
        RevisionedTextDelta, TextDelta,
    };

    pub fn insert(at: usize, s: &str) -> TextDelta {
        let mut delta = TextDelta::default();
        delta.retain(at);
        delta.insert(s);
        delta
    }

    pub fn delete(from: usize, length: usize) -> TextDelta {
        let mut delta = TextDelta::default();
        delta.retain(from);
        delta.delete(length);
        delta
    }

    pub fn replace(from: usize, length: usize, s: &str) -> TextDelta {
        let mut delta = TextDelta::default();
        delta.retain(from);
        delta.delete(length);
        delta.insert(s);
        delta
    }

    pub fn rev_delta(revision: usize, delta: TextDelta) -> RevisionedTextDelta {
        RevisionedTextDelta::new(revision, delta)
    }

    pub fn rev_ed_delta(revision: usize, delta: EditorTextDelta) -> RevisionedEditorTextDelta {
        RevisionedEditorTextDelta::new(revision, delta)
    }

    pub fn range(start: (usize, usize), end: (usize, usize)) -> Range {
        Range {
            start: Position {
                line: start.0,
                character: start.1,
            },
            end: Position {
                line: end.0,
                character: end.1,
            },
        }
    }

    pub fn ed_delta_single(
        start: (usize, usize),
        end: (usize, usize),
        replacement: &str,
    ) -> EditorTextDelta {
        EditorTextDelta(vec![replace_ed(start, end, replacement)])
    }

    pub fn replace_ed(
        start: (usize, usize),
        end: (usize, usize),
        replacement: &str,
    ) -> EditorTextOp {
        EditorTextOp {
            range: range(start, end),
            replacement: replacement.to_string(),
        }
    }

    pub fn rev_ed_delta_single(
        revision: usize,
        start: (usize, usize),
        end: (usize, usize),
        replacement: &str,
    ) -> RevisionedEditorTextDelta {
        rev_ed_delta(revision, ed_delta_single(start, end, replacement))
    }
}

#[cfg(test)]
mod tests {
    /// The verified `position_core` against the Rope-based code it replaced, on every string
    /// of up to 5 chars over an alphabet with LF, CR, CRLF-forming chars, and a non-BMP char.
    mod position_vs_ropey {
        use super::super::{Position, line_starts};
        use anyhow::{Result, bail};
        use ropey::Rope;

        fn old_from(full_offset: usize, content: &str) -> Result<(usize, usize)> {
            let rope = Rope::from_str(content);
            let line = rope.try_char_to_line(full_offset)?;
            let character = full_offset - rope.try_line_to_char(line)?;
            Ok((line, character))
        }

        fn old_to(line: usize, character: usize, content: &str) -> Result<usize> {
            let rope = Rope::from_str(content);
            if line >= rope.len_lines() {
                bail!("line")
            }
            let l = rope.line(line);
            let mut len = l.len_chars();
            if line + 1 < rope.len_lines() {
                len -= 1;
            }
            if character > len {
                bail!("char")
            }
            Ok(rope.try_line_to_char(line)? + character)
        }

        #[test]
        fn matches_ropey_exhaustively() {
            let alphabet = ['a', '\n', '\r', '\u{2028}', '😀'];
            let mut checked = 0;
            for len in 0..=5u32 {
                for code in 0..alphabet.len().pow(len) {
                    let mut n = code;
                    let text: String = std::iter::repeat_with(|| {
                        let c = alphabet[n % alphabet.len()];
                        n /= alphabet.len();
                        c
                    })
                    .take(len as usize)
                    .collect();
                    let (_, total) = line_starts(&text);
                    for off in 0..=total + 1 {
                        let new =
                            Position::try_from_offset(off, &text).map(|p| (p.line, p.character));
                        let old = old_from(off, &text);
                        assert_eq!(new.ok(), old.ok(), "from_offset {off} in {text:?}");
                    }
                    for line in 0..total + 3 {
                        for character in 0..total + 3 {
                            let new = Position { line, character }.try_to_offset(&text);
                            let old = old_to(line, character, &text);
                            assert_eq!(
                                new.ok(),
                                old.ok(),
                                "to_offset ({line},{character}) in {text:?}"
                            );
                            checked += 1;
                        }
                    }
                }
            }
            assert!(checked > 100_000);
        }
    }

    use pretty_assertions::assert_eq;

    use super::factories::*;
    use super::*;

    #[test]
    fn compose_with_empty() {
        let empty = TextDelta::default();

        let mut other = TextDelta::default();
        other.retain(5);
        other.delete(1);
        other.insert("\nhello\n");

        // Note: Ordering of delete and insert is not important, as it leads to the same result.
        // Here, the operational-transform library returns the delete after the insert
        let mut expected_result = TextDelta::default();
        expected_result.retain(5);
        expected_result.insert("\nhello\n");
        expected_result.delete(1);

        assert_eq!(empty.compose(other.clone()), expected_result);
    }

    #[test]
    fn range_forward() {
        assert!(range((0, 0), (0, 1)).is_forward());
        assert!(range((0, 1), (1, 0)).is_forward());
        assert!(!range((0, 1), (0, 0)).is_forward());
        assert!(!range((1, 0), (0, 1)).is_forward());
    }

    #[test]
    fn conversion_editor_to_text_delta_insert() {
        let ed_delta = ed_delta_single((0, 1), (0, 1), "a");
        let delta = TextDelta::try_from_ed_delta(ed_delta, "foo").unwrap();
        assert_eq!(delta, insert(1, "a"));
    }

    #[test]
    fn conversion_editor_to_text_delta_delete() {
        let ed_delta = ed_delta_single((0, 0), (0, 1), "");
        let delta = TextDelta::try_from_ed_delta(ed_delta, "foo").unwrap();
        assert_eq!(delta, delete(0, 1));
    }

    #[test]
    fn conversion_editor_to_text_delta_replacement() {
        let ed_delta = ed_delta_single((0, 5), (1, 0), "\nhello\n");
        let delta = TextDelta::try_from_ed_delta(ed_delta, "hello\n").unwrap();
        let mut expected_delta = TextDelta::default();
        expected_delta.retain(5);
        expected_delta.insert("\nhello\n");
        expected_delta.delete(1);
        assert_eq!(expected_delta, delta);
    }

    #[test]
    fn conversion_editor_to_text_delta_full_line_deletion() {
        let ed_delta = ed_delta_single((0, 0), (1, 0), "");
        let delta = TextDelta::try_from_ed_delta(ed_delta, "a\n").unwrap();
        let mut expected_delta = TextDelta::default();
        expected_delta.delete(2);
        assert_eq!(expected_delta, delta);
    }

    #[test]
    fn conversion_editor_to_text_delta_multiple_operations_is_an_error_not_a_panic() {
        let mut ed_delta = ed_delta_single((0, 0), (0, 0), "a");
        ed_delta
            .0
            .push(ed_delta_single((0, 1), (0, 1), "b").0.remove(0));
        assert!(TextDelta::try_from_ed_delta(ed_delta, "foo").is_err());
    }

    #[test]
    fn conversion_editor_to_text_delta_full_line_deletion_fails() {
        let ed_delta = ed_delta_single((0, 0), (1, 0), "");
        assert!(TextDelta::try_from_ed_delta(ed_delta, "a").is_err());
    }

    #[test]
    fn conversion_editor_to_text_delta_multiline_replacement() {
        let ed_delta = ed_delta_single((1, 0), (2, 0), "xzwei\nx");
        let delta = TextDelta::try_from_ed_delta(ed_delta, "xeins\nzwei\ndrei\n").unwrap();
        let mut expected_delta = TextDelta::default();
        expected_delta.retain(6);
        expected_delta.insert("xzwei\nx");
        expected_delta.delete(5);
        assert_eq!(expected_delta, delta);
    }

    #[test]
    fn conversion_text_delta_to_editor_delta_multiline_replacement() {
        let content = "xeins\nzwei\ndrei\n";

        let mut delta = TextDelta::default();
        delta.retain(6);
        delta.insert("xzwei\nx");
        delta.delete(5);

        let ed_delta = EditorTextDelta::try_from_delta(delta, content);

        let expected_ed_delta = EditorTextDelta(vec![
            replace_ed((1, 0), (1, 0), "xzwei\nx"),
            replace_ed((1, 0), (2, 0), ""),
        ]);
        assert_eq!(ed_delta.unwrap(), expected_ed_delta);
    }

    #[test]
    fn conversion_text_delta_to_editor_delta_replacement() {
        let content = "blubb\n";

        let mut delta = TextDelta::default();
        delta.retain(5);
        delta.insert("\nhello\n");
        delta.delete(1);

        let ed_delta = EditorTextDelta::try_from_delta(delta, content);

        let expected_ed_delta = EditorTextDelta(vec![
            replace_ed((0, 5), (0, 5), "\nhello\n"),
            replace_ed((0, 5), (1, 0), ""),
        ]);

        assert_eq!(ed_delta.unwrap(), expected_ed_delta);
    }

    mod apply_text_delta {
        use super::factories::*;

        #[test]
        fn these_work() {
            assert_eq!(insert(3, "ä").apply_to("äxlü").unwrap(), "äxläü");
            assert_eq!(replace(1, 2, "ä").apply_to("äxlü").unwrap(), "ääü");
            assert_eq!(delete(1, 2).apply_to("äxlü").unwrap(), "äü");
            assert_eq!(delete(0, 5).apply_to("short").unwrap(), "");
        }

        #[test]
        fn delete_too_long() {
            assert!(delete(0, 6).apply_to("short").is_err());
        }

        #[test]
        fn retain_too_long() {
            assert!(replace(0, 6, "hi").apply_to("short").is_err());
        }
    }

    // Test conversion from the difference crate.
    mod dissimilar {
        use dissimilar::diff;

        use super::TextDelta;

        #[test]
        fn same() {
            let mut delta = TextDelta::default();
            delta.retain(6);

            assert_eq!(delta, diff("tö🥕s\nt", "tö🥕s\nt").into());
        }

        #[test]
        fn insertion() {
            let mut delta = TextDelta::default();
            delta.retain(3);
            delta.insert("ü");
            delta.retain(3);

            assert_eq!(delta, diff("tö🥕s\nt", "tö🥕üs\nt").into());
        }

        #[test]
        fn deletion() {
            let mut delta = TextDelta::default();
            delta.retain(2);
            delta.delete(1);
            delta.retain(3);

            assert_eq!(delta, diff("tö🥕s\nt", "tös\nt").into());
        }

        #[test]
        fn complex() {
            let mut delta = TextDelta::default();
            // word => werd
            delta.retain(1);
            delta.delete(1);
            delta.insert("e");

            // word => wordle
            delta.retain(7);
            delta.insert("le");

            // word => word
            delta.retain(6);

            // word => vorort
            delta.delete(1);
            // typos:ignore-next-line
            delta.insert("vor");
            delta.retain(2);
            delta.delete(1);
            delta.insert("t");
            delta.retain(1);

            assert_eq!(
                delta,
                diff("word\nword\nword\nword\n", "werd\nwordle\nword\nvorort\n").into()
            );
        }
    }

    mod position {
        use super::Position;

        #[test]
        fn zero_offset() {
            assert_eq!(
                //       position         0123456 78901 2345
                //       character        0123456 01234 0124
                Position::try_from_offset(0, "hallo,\nneue\nwelt").unwrap(),
                Position {
                    line: 0,
                    character: 0
                }
            );
            assert_eq!(
                Position {
                    line: 0,
                    character: 0
                }
                .try_to_offset("hallo,\nneue\nwelt")
                .unwrap(),
                0
            );
        }

        #[test]
        fn more_offset_first_line() {
            assert_eq!(
                Position::try_from_offset(3, "hallo,\nneue\nwelt").unwrap(),
                Position {
                    line: 0,
                    character: 3
                }
            );
            assert_eq!(
                Position::try_from_offset(3, "h🥕llo,\nneue\nwelt").unwrap(),
                Position {
                    line: 0,
                    character: 3
                }
            );
            assert_eq!(
                Position {
                    line: 0,
                    character: 3
                }
                .try_to_offset("hallo,\nneue\nwelt")
                .unwrap(),
                3
            );
            assert_eq!(
                Position {
                    line: 0,
                    character: 3
                }
                .try_to_offset("h🥕llo,\nneue\nwelt")
                .unwrap(),
                3
            );
            assert_eq!(
                Position {
                    line: 0,
                    character: 6
                }
                .try_to_offset("h🥕llo,\nneue\nwelt")
                .unwrap(),
                6
            );
        }

        #[test]
        fn offset_second_line() {
            assert_eq!(
                Position::try_from_offset(7, "hallo,\nneue\nwelt").unwrap(),
                Position {
                    line: 1,
                    character: 0
                }
            );
            assert_eq!(
                Position::try_from_offset(7, "h🥕llo,\nneue\nwelt").unwrap(),
                Position {
                    line: 1,
                    character: 0
                }
            );
            assert_eq!(
                Position::try_from_offset(9, "hallo,\nneue\nwelt").unwrap(),
                Position {
                    line: 1,
                    character: 2
                }
            );
            assert_eq!(
                Position::try_from_offset(9, "h🥕llo,\nneue\nwelt").unwrap(),
                Position {
                    line: 1,
                    character: 2
                }
            );
            assert_eq!(
                Position::try_from_offset(11, "h🥕llo,\nneue\nwelt").unwrap(),
                Position {
                    line: 1,
                    character: 4
                }
            );
            assert_eq!(
                Position {
                    line: 1,
                    character: 0
                }
                .try_to_offset("hallo,\nneue\nwelt")
                .unwrap(),
                7
            );
            assert_eq!(
                Position {
                    line: 1,
                    character: 0
                }
                .try_to_offset("h🥕llo,\nneue\nwelt")
                .unwrap(),
                7
            );
            assert_eq!(
                Position {
                    line: 1,
                    character: 2
                }
                .try_to_offset("hallo,\nneue\nwelt")
                .unwrap(),
                9
            );
            assert_eq!(
                Position {
                    line: 1,
                    character: 2
                }
                .try_to_offset("h🥕llo,\nneue\nwelt")
                .unwrap(),
                9
            );
        }

        #[test]
        fn offset_third_line() {
            assert_eq!(
                Position::try_from_offset(12, "hallo,\nneue\nwelt").unwrap(),
                Position {
                    line: 2,
                    character: 0
                }
            );
            assert_eq!(
                Position::try_from_offset(12, "h🥕llo,\nneue\nwelt").unwrap(),
                Position {
                    line: 2,
                    character: 0
                }
            );
            assert_eq!(
                Position::try_from_offset(15, "hallo,\nneue\nwelt").unwrap(),
                Position {
                    line: 2,
                    character: 3
                }
            );
            assert_eq!(
                Position::try_from_offset(15, "h🥕llo,\nneue\nwelt").unwrap(),
                Position {
                    line: 2,
                    character: 3
                }
            );
            assert_eq!(
                Position {
                    line: 2,
                    character: 0
                }
                .try_to_offset("hallo,\nneue\nwelt")
                .unwrap(),
                12
            );
            assert_eq!(
                Position {
                    line: 2,
                    character: 0
                }
                .try_to_offset("h🥕llo,\nneue\nwelt")
                .unwrap(),
                12
            );
            assert_eq!(
                Position {
                    line: 2,
                    character: 3
                }
                .try_to_offset("hallo,\nneue\nwelt")
                .unwrap(),
                15
            );
            assert_eq!(
                Position {
                    line: 2,
                    character: 3
                }
                .try_to_offset("h🥕llo,\nneue\nwelt")
                .unwrap(),
                15
            );
        }

        #[test]
        fn last_implicit_newline_does_not_panic() {
            assert_eq!(
                Position::try_from_offset(16, "h🥕llo,\nneue\nwelt").unwrap(),
                Position {
                    line: 2,
                    character: 4
                }
            );
            assert_eq!(
                Position {
                    line: 2,
                    character: 4
                }
                .try_to_offset("h🥕llo,\nneue\nwelt")
                .unwrap(),
                16
            );
        }

        #[test]
        fn referencing_after_last_lines() {
            assert_eq!(
                Position {
                    line: 1,
                    character: 0
                },
                Position::try_from_offset(2, "a\n").unwrap()
            );

            assert_eq!(
                Position {
                    line: 1,
                    character: 0
                }
                .try_to_offset("a\n")
                .unwrap(),
                2
            );
        }

        #[test]
        fn referencing_one_after_end_of_line_fails() {
            assert!(
                Position {
                    line: 0,
                    character: 2,
                }
                .try_to_offset("a\n")
                .is_err()
            );
        }

        #[test]
        fn referencing_two_after_end_of_line_fails() {
            assert!(
                Position {
                    line: 0,
                    character: 3,
                }
                .try_to_offset("ab\n")
                .is_err()
            );
        }

        #[test]
        fn referencing_after_last_line_fails() {
            assert!(
                Position {
                    line: 1,
                    character: 0,
                }
                .try_to_offset("a")
                .is_err()
            );
        }

        #[test]
        fn offset_after_end_fails() {
            assert!(Position::try_from_offset(2, "a").is_err());
        }

        #[test]
        fn referencing_two_lines_after_last_line_fails() {
            assert!(
                Position {
                    line: 2,
                    character: 0
                }
                .try_to_offset("a")
                .is_err()
            );
        }

        #[test]
        fn referencing_after_last_line_with_try_to_fails() {
            assert!(
                Position {
                    line: 2,
                    character: 0,
                }
                .try_to_offset("a\n")
                .is_err()
            );
        }

        #[test]
        fn offset_out_of_bounds_from_offset() {
            assert!(Position::try_from_offset(17, "h🥕llo,\nneue\nwelt").is_err());
        }

        #[test]
        fn line_too_short() {
            assert!(
                Position {
                    line: 1,
                    character: 5,
                }
                .try_to_offset("h🥕llo\nwelt")
                .is_err()
            );
        }

        #[test]
        fn carriage_return_is_an_ordinary_character() {
            // Only `\n` ends a line (see `only_line_feed_starts_a_line_for_unicode_breaks`).
            let content = "a\rb";
            let pos = Position {
                line: 0,
                character: 2,
            };
            assert_eq!(pos.try_to_offset(content).unwrap(), 2);
            assert_eq!(Position::try_from_offset(2, content).unwrap(), pos);
        }

        /// Editors (Neovim, Emacs, VS Code) number lines by `\n` only, except that VS Code
        /// also breaks at `\r\n` and a lone `\r`. The daemon must not break at any other
        /// character, or it maps editor positions to the wrong offset.
        #[test]
        fn only_line_feed_starts_a_line_for_unicode_breaks() {
            for brk in ['\u{0B}', '\u{0C}', '\u{85}', '\u{2028}', '\u{2029}', '\r'] {
                let content = format!("a{brk}b\nc");
                // chars: a, brk, b, \n, c
                assert_eq!(
                    Position {
                        line: 1,
                        character: 0
                    }
                    .try_to_offset(&content)
                    .unwrap(),
                    4,
                    "{brk:?}"
                );
                assert_eq!(
                    Position::try_from_offset(4, &content).unwrap(),
                    Position {
                        line: 1,
                        character: 0
                    },
                    "{brk:?}"
                );
                assert_eq!(
                    Position {
                        line: 0,
                        character: 3
                    }
                    .try_to_offset(&content)
                    .unwrap(),
                    3,
                    "{brk:?}"
                );
                assert!(
                    Position {
                        line: 2,
                        character: 0
                    }
                    .try_to_offset(&content)
                    .is_err(),
                    "{brk:?}"
                );
            }
        }

        #[test]
        fn crlf_is_two_chars_of_line_zero() {
            let content = "a\r\nb";
            // VS Code reports (0, 1) for the end of "a"; (0, 2) lies between CR and LF.
            for (line, character, offset) in [(0, 1, 1), (0, 2, 2), (1, 0, 3), (1, 1, 4)] {
                let pos = Position { line, character };
                assert_eq!(pos.try_to_offset(content).unwrap(), offset);
                assert_eq!(Position::try_from_offset(offset, content).unwrap(), pos);
            }
            assert!(
                Position {
                    line: 0,
                    character: 3
                }
                .try_to_offset(content)
                .is_err()
            );
        }
    }

    #[test]
    fn checked_diff_scripts_turn_old_into_new() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let mut rng = StdRng::seed_from_u64(11);
        let alphabet = ["x", "y", "\n", "é", "🥕", " "];
        let mut random = || -> String {
            let n = rng.random_range(0..14);
            std::iter::repeat_with(|| alphabet[rng.random_range(0..alphabet.len())])
                .take(n)
                .collect()
        };
        for _ in 0..300 {
            let (a, b) = (random(), random());
            let chunks = checked_diff(&a, &b);
            assert!(chunks_reconstruct(&chunks, &a, &b), "{a:?} -> {b:?}");
            let delta = TextDelta::from(chunks);
            assert_eq!(delta.apply_to(&a).unwrap(), b);
        }
    }

    #[test]
    fn insertions_and_deletions_are_whole_lines_where_possible() {
        let items = "\\item A\n\\item B\n";
        for (text, delta, expected) in [
            // The first of two items is deleted, or one is inserted before the second.
            (items, delete(6, 8), delete(0, 8)),
            (
                "x\n\\item B\n",
                insert(8, "A\n\\item "),
                insert(2, "\\item A\n"),
            ),
            // The last line is added with the line break before it.
            ("a\nb\n", insert(3, "\nc"), insert(4, "c\n")),
            ("a\nb\n", delete(1, 2), delete(1, 2)),
            ("é\né🙂\n", delete(1, 2), delete(0, 2)),
            // Already whole lines, or none.
            ("a\nb\n", delete(2, 2), delete(2, 2)),
            ("a\nb\n", insert(2, "x\n"), insert(2, "x\n")),
            ("aaa", delete(2, 1), delete(2, 1)),
            ("ab\ncd\n", delete(1, 3), delete(1, 3)),
            ("a\nb", delete(1, 2), delete(1, 2)),
            // A replacement stays as it is.
            (items, replace(6, 8, "C"), replace(6, 8, "C")),
        ] {
            assert_eq!(
                delta.clone().whole_lines(text),
                expected,
                "{text:?} {delta}"
            );
        }
    }

    #[test]
    fn a_replacement_of_lines_keeps_the_lines_that_stay() {
        let text = "top\none\ntwo\nend\n";
        // Two lines typed far apart, reported as one range.
        let mut expected = TextDelta::default();
        expected.retain(4);
        expected.insert("new\n");
        expected.retain(8);
        expected.insert("more\n");
        let changed = replace(4, 8, "new\none\ntwo\nmore\n").only_changed_lines(text);
        // As an `OperationSeq`, equal neighbours are one.
        assert_eq!(OperationSeq::from(changed), expected.into());
        // Inside a line, and for one kind of change, everything stays as reported.
        for delta in [replace(4, 3, "two"), insert(4, "a\nb\n"), delete(4, 8)] {
            assert_eq!(delta.clone().only_changed_lines(text), delta);
        }
    }

    #[test]
    fn whole_lines_do_not_change_the_result() {
        let mut n_moved = 0;
        for bits in 0..1usize << 8 {
            let text: String = (0..8)
                .map(|at| if bits >> at & 1 == 1 { 'a' } else { '\n' })
                .collect();
            for start in 0..=8 {
                for length in 1..=8 {
                    let block: String = text.chars().rev().take(length).collect();
                    let mut deltas = vec![insert(start, &block)];
                    if start + length <= 8 {
                        deltas.push(delete(start, length));
                    }
                    for delta in deltas {
                        let moved = delta.clone().whole_lines(&text);
                        assert_eq!(
                            moved.apply_to(&text).expect("fits"),
                            delta.apply_to(&text).expect("fits"),
                            "{text:?} {delta} {moved}"
                        );
                        n_moved += usize::from(moved != delta);
                    }
                }
            }
        }
        assert!(n_moved > 1000, "{n_moved}");
    }

    /// Lines that others added, removed or changed are described as such, not as cuts inside
    /// other lines that happen to share letters.
    #[test]
    fn a_diff_of_lines_does_not_cut_unrelated_lines() {
        use Chunk::{Delete, Equal, Insert};
        // `b-nvim-204` was deleted and two lines were added in its place.
        assert_eq!(
            checked_diff("top\nb-nvim-204\nend\n", "top\na-agent-26\nc-item-9\nend\n"),
            vec![
                Equal("top\n"),
                Delete("b-nvim-204\n"),
                Insert("a-agent-26\n"),
                Insert("c-item-9\n"),
                Equal("end\n"),
            ]
        );
        // One of two items was deleted: the whole line, not `A⏎\item `.
        assert_eq!(
            checked_diff("\\item A\n\\item B\n", "\\item B\n"),
            vec![Delete("\\item A\n"), Equal("\\item B\n")]
        );
        // Lines that differ from their first character on are different lines.
        assert_eq!(
            checked_diff("b-nvim-8\n", "d-nvim-113\n"),
            vec![Delete("b-nvim-8\n"), Insert("d-nvim-113\n")]
        );
        // A changed word stays a changed word.
        assert_eq!(
            checked_diff("one\nthe big cat\n", "one\nnew\nthe cat\n"),
            vec![
                Equal("one\n"),
                Insert("new\n"),
                Equal("the "),
                Delete("big "),
                Equal("cat\n"),
            ]
        );
        // A paragraph with new line breaks keeps its words.
        let inserted: String = checked_diff(
            "It is a truth universally\nacknowledged, that a man\n",
            "It is a truth\nuniversally acknowledged,\nthat a man\n",
        )
        .into_iter()
        .filter_map(|chunk| match chunk {
            Insert(text) => Some(text),
            _ => None,
        })
        .collect();
        assert_eq!(inserted.trim(), "", "only spaces and line breaks");
    }

    /// A changed line whose end stays is not a line that stays.
    #[test]
    fn a_replacement_without_a_line_that_stays_is_one_change() {
        let text = "top\nx = old;\nnext\n";
        let whole = replace(4, 9, "x = new;\n");
        assert_eq!(whole.clone().only_changed_lines(text), whole);
        // New spaces keep the words.
        let indented = replace(4, 14, "  x = old;\n  next\n").only_changed_lines(text);
        assert_eq!(
            indented.apply_to(text).unwrap(),
            "top\n  x = old;\n  next\n"
        );
        assert!(!indented.0.iter().any(|op| matches!(op, TextOp::Delete(_))));
    }

    /// A formatter changes most lines of a big file, in one edit.
    #[test]
    fn a_replacement_of_a_big_text_has_a_limited_number_of_changes() {
        let line = |i: usize| format!("line {i} with some words of its own\n");
        let old: String = (0..3_000).map(line).collect();
        let new: String = (0..3_000)
            .map(|i| {
                if i % 10 == 0 {
                    line(i)
                } else {
                    line(i).replace("its own", "the others")
                }
            })
            .collect();
        let delta = replace(0, old.chars().count(), &new).only_changed_lines(&old);
        assert_eq!(delta.apply_to(&old).unwrap(), new);
        let n_changes = delta
            .0
            .iter()
            .filter(|op| matches!(op, TextOp::Insert(_)))
            .count();
        assert!(
            (2..=MAX_PIECES_WORK / old.len() + 1).contains(&n_changes),
            "{n_changes}"
        );
    }

    /// Two people change a line at the same time, one of them from outside or while away: both
    /// changes end up in that line, as in the daemon's merge of a file.
    #[test]
    fn changes_of_one_line_merge() {
        for (base, theirs, outside, expected) in [
            (
                "the cat\nnext\n",
                "the cat sat\nnext\n",
                "The cat\nnext\n",
                "The cat sat\nnext\n",
            ),
            (
                "// foo(a)\nnext\n",
                "// foo(a, b)\nnext\n",
                "foo(a)\nnext\n",
                "foo(a, b)\nnext\n",
            ),
            (
                "a\n    foo()\nz\n",
                "a\n    foo(x)\nz\n",
                "A\nfoo()\nz\n",
                "A\nfoo(x)\nz\n",
            ),
            (
                "1. one\n2. two\n",
                "1. one more\n2. two\n",
                "0. new\n2. one\n3. two\n",
                "0. new\n2. one more\n3. two\n",
            ),
            // Typed on an empty line, while spaces change around it.
            (
                "foo\n\nbar\n",
                "foo\nhello\nbar\n",
                "foo \n\nbar\n",
                "foo \nhello\nbar\n",
            ),
            (
                "x\n\ny\n",
                "x\nhello\ny\n",
                "x\n    \ny\n",
                "x\nhello    \ny\n",
            ),
            ("a\n\n\n  b\n", "a!\n\n\n  b\n", "a\n\n  b\n", "a!\n\n  b\n"),
        ] {
            let shared: OperationSeq = TextDelta::from(checked_diff(base, theirs)).into();
            let outside: OperationSeq = TextDelta::from(checked_diff(base, outside)).into();
            let (_, outside) = shared.transform(&outside).unwrap();
            assert_eq!(TextDelta::from(outside).apply_to(theirs).unwrap(), expected);
        }
    }

    /// Also when much changed. A limit on the size of the texts once led to a comparison by
    /// characters, which ran lines of different people together in long sessions.
    #[test]
    fn a_diff_of_many_lines_does_not_cut_unrelated_lines() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let mut rng = StdRng::seed_from_u64(3);
        for n_lines in [50, 500, 3000] {
            let mut line = |i: usize| {
                let person = ["a", "b", "c", "d"][rng.random_range(0..4)];
                format!("{person}-nvim-{i}\n")
            };
            let old: Vec<String> = (0..n_lines).map(&mut line).collect();
            let mut new: Vec<String> = vec![];
            for (i, kept) in old.iter().enumerate() {
                if i % 3 != 0 {
                    new.push(kept.clone());
                }
                if i % 2 == 0 {
                    new.push(line(n_lines + i));
                }
            }
            let (old_text, new_text) = (old.concat(), new.concat());
            let chunks = checked_diff(&old_text, &new_text);
            let n_kept = chunks
                .iter()
                .filter(|chunk| matches!(chunk, Chunk::Equal(text) if text.ends_with('\n') && text.len() > 5))
                .count();
            assert!(n_kept >= old.len() * 2 / 3, "{n_kept} of {n_lines}");
            for chunk in chunks {
                if let Chunk::Delete(text) = chunk {
                    // A line of the same person may have changed its number; the line break stays.
                    assert!(
                        old.iter().any(|line| line == text) || !text.contains('\n'),
                        "{text:?}"
                    );
                }
            }
        }
        // One line that is longer than the table for characters.
        let long = "words of a long line ".repeat(200);
        let (old, new) = (format!("{long}\n"), format!("My {long}, changed\n"));
        assert!(!checked_diff(&old, &new).contains(&Chunk::Delete(&old)));
    }

    /// With every character different, the characters a script inserts are exactly those of the
    /// new text that the old one lacks. `dissimilar::diff` does not guarantee that (it replaces
    /// a stretch to make the script readable), and a merge that applies an edit from such a script
    /// repeats the characters it re-inserts.
    #[test]
    fn diff_of_distinct_characters_inserts_only_new_characters() {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        let alphabet: Vec<char> = ('\u{4e00}'..).take(40).collect();
        let mut rng = StdRng::seed_from_u64(5);
        for _ in 0..2000 {
            let base: Vec<char> = alphabet[..rng.random_range(1..12)].to_vec();
            let mut new = base.clone();
            // Insertions and deletions only: moving a character is a deletion and an insertion.
            for _ in 0..rng.random_range(1..5) {
                if rng.random_bool(0.5) && !new.is_empty() {
                    new.remove(rng.random_range(0..new.len()));
                } else {
                    let at = rng.random_range(0..=new.len());
                    let fresh = alphabet[rng.random_range(12..40)];
                    if !new.contains(&fresh) {
                        new.insert(at, fresh);
                    }
                }
            }
            let (old, new): (String, String) = (base.iter().collect(), new.iter().collect());
            let inserted: String = checked_diff(&old, &new)
                .into_iter()
                .filter_map(|chunk| match chunk {
                    Chunk::Insert(text) => Some(text),
                    _ => None,
                })
                .collect();
            assert!(
                !inserted.chars().any(|c| old.contains(c)),
                "{old:?} -> {new:?} inserts {inserted:?}"
            );
        }
    }

    #[test]
    fn equal_texts_diff_to_no_edit() {
        assert_eq!(checked_diff("", ""), vec![]);
        assert_eq!(checked_diff("same", "same"), vec![Chunk::Equal("same")]);
    }

    #[test]
    fn chunk_scripts_that_do_not_reconstruct_are_rejected() {
        assert!(!chunks_reconstruct(&[Chunk::Equal("a")], "ab", "ab"));
        assert!(!chunks_reconstruct(&[Chunk::Delete("a")], "b", ""));
        assert!(!chunks_reconstruct(&[Chunk::Insert("b")], "", "c"));
        assert!(!chunks_reconstruct(
            &[Chunk::Equal("a"), Chunk::Insert("b")],
            "a",
            "ac"
        ));
        assert!(chunks_reconstruct(
            &[Chunk::Equal("a"), Chunk::Delete("x"), Chunk::Insert("y")],
            "ax",
            "ay"
        ));
    }
}
