// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

#![allow(dead_code)]

use anyhow::{Context, Result, bail};
use operational_transform::OperationSeq;
use tracing::{debug, warn};

use crate::ot_core::{OtCore, OtOp, Reject};
use crate::types::{EditorTextDelta, RevisionedEditorTextDelta, RevisionedTextDelta, TextDelta};

///    `OTServer` receives operations from both the CRDT world, and one editor and makes sure that
///    the editor operations (which might be based on an older document) are applicable to the
///    state that the CRDT is tracking.
///
///    Here's a broader example of how it works, when employed in a context of a daemon (the
///    caller, which needs to make sure, that operations are communicated both ways).
///
///    1. The daemon starts with an empty list of operations (corresponding to an empty/unchanged document)
///    2. It applies the d1 operation to it, which the editor also receives and applies.
///    3. The daemon applies d2 and d3, and sends them to the editor (thinking these would put it
///       into the same state).
///       It also sends along the editor revision, which is the number of ops received by the editor,
///       which is basically the column, and specifies the point the ops apply to. (Here: 0).
///    4. But the editor has made concurrent edits e1 and e2 in the meantime. It rejects d2 and d3.
///       It sends e1 and e2 to the daemon, along with the daemon revision, which is the number of ops
///       it has received from the daemon (the row).
///    5. The daemon transforms e1 and e2 through d2 and d3, creating e1' and e2', and applies them
///       to the document. It sends d2' and d3' to the editor, along with the editor revision (2).
///    6. The editor receives d2' and applies it, but then makes edit e3, and sends it to the daemon.
///       The editor rejects d3', because it is received after e3 was created.
///    7. The daemon meanwhile makes edit d4. Upon receiving e3, it transforms it against d3' and d4,
///       and sends d3'' and d4' to the editor. It applies d4 and e3'' to the document.
///    8. The editor receives d3'' and d4', and applies them. Both sides now have the same document.
///
///    In fact, the daemon joins what it sends again into one operation (d2' and d3' in step 5, d3'' and
///    d4' in step 7), which then counts as one daemon revision.
///
///
///     ---- the right axis is the editor revision --->
///    |
///    | the down axis is the daemon revision
///    |
///    v
///        *
///        |
///     d1 |
///        v  e1      e2
///        * ----> * ----> *
///        |       |       |
///     d2 |       |       | d2'
///        v       v       v  e3
///        * ----> * ----> * ----> *          Ops in the rightmost column need
///        |       |       |       |          to be queued by us, because
///     d3 |       |       | d3'   | d3''     we don't know whether the
///        v  e1'  v  e2'  v  e3'  v          editor accepted them. (d3'' and d4')
///        * ----> * ----> * ----> *
///                        |       |
///    The lower        d4 |       | d4'
///    zig-zag is          v  e3'' v
///    the operations      * ----> *
///    log saved by the
///    daemon.
///    (d1, d2, d3, e1', e2', d4, e3'')
///
///
#[derive(Debug)]
#[must_use]
pub struct OTServer {
    /// Revision counters, unconfirmed queue and texts; its transitions are verified in
    /// `ot_core.rs`. This file is the trusted glue around it.
    core: OtCore<OperationSeq>,
    /// History of all applied operations (not read; outside the verified core).
    operations: Vec<OperationSeq>,
}

/// These must meet the `OtOp` ensures in `ot_core.rs`; proved for copies of them that CI compares, in
/// `verification/daemon_proof/ot_glue_link.rs` (apply = the op's effect,
/// transform = TP1-satisfying transform including the base-length padding, copy = clone).
impl OtOp for OperationSeq {
    fn fits_in(d: &str, o: &Self) -> bool {
        o.base_len() <= d.chars().count()
    }

    fn apply(d: &str, o: &Self) -> String {
        OTServer::force_apply(d, o.clone())
    }

    fn transform(my_op_seq: &Self, their_op_seq: &Self) -> (Self, Self) {
        let mut my_op_seq = my_op_seq.clone();
        let mut their_op_seq = their_op_seq.clone();
        // transform expects both operations to have the same base_len. See also:
        // https://docs.rs/operational-transform/0.6.1/src/operational_transform/lib.rs.html#345
        // Currently we are implementing this method on data that doesn't carry this 'global' knowledge.
        // So we'll workaround by manually fixing the base_len, if one of the operations is shorter.
        // We do so by simply retaining the required number of characters at the end
        if my_op_seq.base_len() < their_op_seq.base_len() {
            let diff = their_op_seq.base_len() - my_op_seq.base_len();
            my_op_seq.retain(diff as u64);
        } else {
            let diff = my_op_seq.base_len() - their_op_seq.base_len();
            their_op_seq.retain(diff as u64);
        }
        my_op_seq.transform(&their_op_seq).unwrap_or_else(|_| {
            panic!(
                "Could not transform operations {:?} on top of {:?}.",
                their_op_seq.ops(),
                my_op_seq.ops()
            )
        })
    }

    fn copy(&self) -> Self {
        self.clone()
    }
}

/// One operation that does what `first` and then `second` do.
fn then(mut first: OperationSeq, second: &OperationSeq) -> Option<OperationSeq> {
    let mut second = second.clone();
    // As in `transform`: one that is too short leaves the end of the text as it is.
    if first.target_len() < second.base_len() {
        first.retain((second.base_len() - first.target_len()) as u64);
    } else {
        second.retain((first.target_len() - second.base_len()) as u64);
    }
    first.compose(&second).ok()
}

/// The error for a refusal by `OtCore`; the decision itself is verified there.
fn reject_error(reject: Reject) -> anyhow::Error {
    match reject {
        Reject::Future => anyhow::anyhow!("Editor has seen a daemon revision from the future."),
        Reject::Stale => {
            anyhow::anyhow!("We don't have enough operations cached. Was this already processed?")
        }
        Reject::Overflow => anyhow::anyhow!("Editor revision overflow."),
        Reject::NoFit => {
            anyhow::anyhow!("The edit from the editor does not fit the content it is based on.")
        }
    }
}

impl Default for OTServer {
    fn default() -> Self {
        Self::new(String::new())
    }
}

impl OTServer {
    pub fn new(initial_content: String) -> Self {
        Self {
            core: OtCore::new(initial_content),
            operations: Vec::new(),
        }
    }

    /// Err leaves the state unchanged (all checks happen before `OtCore::crdt_change`).
    pub fn apply_crdt_change(&mut self, delta: &TextDelta) -> Result<RevisionedEditorTextDelta> {
        let op_seq: OperationSeq = delta.clone().into();
        // Use "previous" content to transform into editor text delta.
        let editor_delta = EditorTextDelta::try_from_delta(delta.clone(), &self.core.current_content).context("Failed to convert delta to editor delta, under the given content. Was the edit invalid?")?;

        // We can apply the change immediately.
        // We assume that the editor is up-to-date, and send the operation to it.
        // If it can't accept it, we will transform and send it later.
        let revision = match self.core.crdt_change(op_seq.clone()) {
            Ok(revision) => revision,
            Err(Reject::Overflow) => bail!("Daemon revision overflow."),
            Err(_) => bail!("CRDT change does not fit the current content."),
        };
        self.operations.push(op_seq);
        Ok(RevisionedEditorTextDelta {
            revision,
            delta: editor_delta,
        })
    }

    /// Err leaves the state unchanged: `OtCore::editor_base` validates without mutating, the
    /// conversion runs against its result, and only then `OtCore::editor_op` mutates.
    pub fn apply_editor_operation(
        &mut self,
        rev_editor_delta: RevisionedEditorTextDelta,
    ) -> Result<(TextDelta, Vec<RevisionedEditorTextDelta>)> {
        let daemon_revision = rev_editor_delta.revision;
        // The operation might apply to an older daemon revision; the core transforms it through
        // the daemon operations that have happened since then, and drops the ones the editor
        // has now seen (confirmed) from the editor queue.
        let base = self
            .core
            .editor_base(daemon_revision)
            .map_err(reject_error)?;
        // `editor_base` passed, so `daemon_revision <= self.core.daemon_revision`.
        let daemon_operations_to_transform = self.core.daemon_revision - daemon_revision;
        debug!(
            "Editor is confirming {} operations, there are still {} unconfirmed operations.",
            self.core.editor_queue.len() - daemon_operations_to_transform,
            daemon_operations_to_transform,
        );
        if daemon_operations_to_transform > 50 {
            warn!(
                "Editor is {} operations behind, it might have trouble catching up?",
                daemon_operations_to_transform
            );
        }
        let rev_delta = RevisionedTextDelta::try_from_rev_ed_delta(rev_editor_delta, &base)
            .context(
                "The edit received from the editor has a range that doesn't fit the current content",
            )?;
        let op_seq: OperationSeq = rev_delta.delta.only_changed_lines(&base).into();
        // Verified: this fails only if the op does not fit `base` (`editor_base` just passed).
        let op_seq = self
            .core
            .editor_op(daemon_revision, &op_seq)
            .map_err(reject_error)?;
        self.operations.push(op_seq.clone());
        self.join_queue();

        let deltas_for_editor = self.deltas_for_editor();

        Ok((op_seq.into(), deltas_for_editor))
    }

    /// The editor ignores every daemon edit that crossed one of its own, and gets it again. Many of
    /// its edits that cross many of the daemon's would otherwise cost the product of both.
    fn join_queue(&mut self) {
        let [first, rest @ ..] = self.core.editor_queue.as_slice() else {
            return;
        };
        if rest.is_empty() {
            return;
        }
        // Verified: where the joined operation gives another text, the queue stays as it is.
        let is_joined = rest
            .iter()
            .try_fold(first.clone(), then)
            .is_some_and(|joined| self.core.join_queue(joined));
        if !is_joined {
            warn!("Could not join the edits for the editor; sending each of them again.");
        }
    }

    fn deltas_for_editor(&self) -> Vec<RevisionedEditorTextDelta> {
        self.core
            .queue_bases()
            .iter()
            .zip(&self.core.editor_queue)
            .map(|(document, editor_op)| {
                let delta: TextDelta = editor_op.clone().into();
                let ed_delta = EditorTextDelta::try_from_delta(delta, document).expect("It should always be possible to convert delta to editor delta when calculating edits to send to editor in OT Server");
                RevisionedEditorTextDelta::new(self.core.editor_revision, ed_delta)
            })
            .collect()
    }

    #[must_use]
    pub const fn editor_revision(&self) -> usize {
        self.core.editor_revision
    }

    #[must_use]
    pub fn current_content(&self) -> &str {
        &self.core.current_content
    }

    #[must_use]
    fn force_apply(document: &str, mut op_seq: OperationSeq) -> String {
        let doc_chars = document.chars().count();
        if op_seq.base_len() < doc_chars {
            op_seq.retain((doc_chars - op_seq.base_len()) as u64);
        }
        op_seq.apply(document).unwrap_or_else(|_| {
            panic!("Could not apply operation {op_seq:?} to string with length {doc_chars} ('{document:?}')")
        })
    }
}

#[cfg(test)]
mod tests {
    use tracing_test::traced_test;

    use super::*;
    use crate::types::factories::*;

    /// Transforms `their_op_seq` through `my_operations` (what `OtCore::editor_op` does inline).
    fn transform_through_operations(
        mut their_op_seq: OperationSeq,
        my_operations: &[OperationSeq],
    ) -> (OperationSeq, Vec<OperationSeq>) {
        let mut transformed_my_operations = Vec::new();
        for my_op_seq in my_operations {
            let (my_prime, their_prime) = OtOp::transform(my_op_seq, &their_op_seq);
            transformed_my_operations.push(my_prime);
            their_op_seq = their_prime;
        }
        (their_op_seq, transformed_my_operations)
    }

    fn compose(delta1: TextDelta, delta2: TextDelta) -> TextDelta {
        operational_transform_internals::ot_compose(delta1.into(), delta2.into()).into()
    }

    mod ot_server_public_interface {
        use super::*;

        /// A rejected editor edit leaves the server untouched (`OtCore::editor_base`
        /// validates before `OtCore::editor_op` mutates); previously the editor revision was
        /// bumped and the queue drained first.
        #[test]
        fn rejected_editor_edit_leaves_state_unchanged() {
            let mut ot_server: OTServer = OTServer::new("hello".into());
            ot_server.apply_crdt_change(&insert(1, "x")).unwrap();
            let before = format!("{:?}", ot_server.core);
            // From the future.
            assert!(
                ot_server
                    .apply_editor_operation(rev_ed_delta_single(2, (0, 0), (0, 0), "a"))
                    .is_err()
            );
            // Range outside the text the editor saw (daemon revision 1: "hxello").
            assert!(
                ot_server
                    .apply_editor_operation(rev_ed_delta_single(1, (0, 9), (0, 9), "a"))
                    .is_err()
            );
            assert_eq!(format!("{:?}", ot_server.core), before);
        }

        /// An editor reports two typed lines and everything between them as one replacement, while
        /// the daemon has already deleted a line between them. That line stays deleted.
        #[test]
        fn a_reported_range_does_not_undo_what_others_did_inside_it() {
            let text = "top\ngone\nstays\nend\n";
            let mut ot_server: OTServer = OTServer::new(text.into());
            ot_server.apply_crdt_change(&delete(4, 5)).unwrap();
            let (to_crdt, _) = ot_server
                .apply_editor_operation(rev_ed_delta_single(
                    0,
                    (1, 0),
                    (3, 0),
                    "first\ngone\nstays\nsecond\n",
                ))
                .unwrap();
            assert_eq!(
                to_crdt.apply_to("top\nstays\nend\n").unwrap(),
                "top\nfirst\nstays\nsecond\nend\n"
            );
        }

        #[traced_test]
        #[test]
        fn routes_operations_through_server() {
            let mut ot_server: OTServer = OTServer::new("hello".into());

            let to_editor = ot_server.apply_crdt_change(&insert(1, "x"));
            let expected = EditorTextDelta::try_from_delta(insert(1, "x"), "hello");
            assert_eq!(to_editor.unwrap(), rev_ed_delta(0, expected.unwrap()));

            let (to_crdt, to_editor) = ot_server
                .apply_editor_operation(rev_ed_delta_single(0, (0, 2), (0, 2), "y"))
                .unwrap();
            assert_eq!(to_crdt, insert(3, "y"));
            let expected = EditorTextDelta::try_from_delta(insert(1, "x"), "heyllo");
            assert_eq!(to_editor, vec![rev_ed_delta(1, expected.unwrap())]);

            assert_eq!(
                ot_server.operations,
                vec![insert(1, "x").into(), insert(3, "y").into()]
            );
            assert_eq!(ot_server.current_content(), "hxeyllo");

            let to_editor = ot_server.apply_crdt_change(&insert(3, "z"));
            let expected = EditorTextDelta::try_from_delta(insert(3, "z"), "TODO");
            assert_eq!(to_editor.unwrap(), rev_ed_delta(1, expected.unwrap()));

            assert_eq!(ot_server.current_content(), "hxezyllo");

            // editor thinks: hxeyllo -> hlo
            let (to_crdt, to_editor) = ot_server
                .apply_editor_operation(rev_ed_delta_single(1, (0, 1), (0, 5), ""))
                .unwrap();
            assert_eq!(to_crdt, compose(delete(1, 2), delete(2, 2)));
            let expected = EditorTextDelta::try_from_delta(insert(1, "z"), "hlo");
            assert_eq!(to_editor, vec![rev_ed_delta(2, expected.unwrap())]);

            assert_eq!(ot_server.current_content(), "hzlo");
            assert_eq!(
                ot_server.operations,
                vec![
                    insert(1, "x").into(),
                    insert(3, "y").into(),
                    insert(3, "z").into(),
                    compose(delete(1, 2), delete(2, 2)).into()
                ]
            );

            assert_eq!(ot_server.core.editor_queue, vec![insert(1, "z").into(),]);
            assert_eq!(ot_server.core.last_confirmed_editor_content, "hlo");

            // Note: We're not testing some of the returned values.
            // We're mostly interested in the created structure.
            let (_to_crdt, _to_editor) = ot_server
                .apply_editor_operation(rev_ed_delta_single(2, (0, 4), (0, 4), "!"))
                .unwrap();
            assert_eq!(ot_server.core.editor_queue, vec![]);
            assert_eq!(ot_server.core.last_confirmed_editor_content, "hzlo!");

            let _to_editor = ot_server.apply_crdt_change(&insert(1, "o"));
            let _to_editor = ot_server.apply_crdt_change(&insert(2, "\n"));
            let (_to_crdt, _to_editor) = ot_server
                .apply_editor_operation(rev_ed_delta_single(2, (0, 5), (0, 5), "\nblubb"))
                .unwrap();

            assert_eq!(ot_server.core.editor_queue.len(), 1, "both joined");
            assert_eq!(ot_server.core.last_confirmed_editor_content, "hzlo!\nblubb");
            assert_eq!(ot_server.current_content(), "ho\nzlo!\nblubb");
        }

        #[test]
        fn can_do_newline_stuff() {
            let mut ot_server: OTServer = OTServer::default();
            ot_server
                .apply_crdt_change(&insert(0, "Let's say\nthis could be\na poem."))
                .unwrap();
            ot_server
                .apply_editor_operation(rev_ed_delta_single(
                    ot_server.core.daemon_revision,
                    (0, 0),
                    (0, 0),
                    "THE POEM\n",
                ))
                .unwrap();

            assert_eq!(
                ot_server.current_content(),
                "THE POEM\nLet's say\nthis could be\na poem."
            );

            // both do a replacement at the "same time", but not overlapping.

            // Note: using len because all is ascii and .chars().count() is more noise.
            ot_server
                .apply_crdt_change(&replace(
                    "THE POEM\nLet's say\n".len(), // skip
                    "this could".len(),            // replace
                    "I want to",                   // by
                ))
                .unwrap();

            ot_server
                .apply_editor_operation(rev_ed_delta_single(
                    ot_server.core.daemon_revision - 1, // same time
                    (3, 0),
                    (3, "a poem".len()),
                    "the boss",
                ))
                .unwrap();

            assert_eq!(
                ot_server.current_content(),
                "THE POEM\nLet's say\nI want to be\nthe boss."
            );
        }

        #[test]
        fn newline_join_behavior() {
            let content = "hello\nworld\n";
            let mut ot_server: OTServer = OTServer::new(content.to_string());
            let (to_crdt_1, _) = ot_server
                .apply_editor_operation(rev_ed_delta_single(0, (0, 5), (0, 5), " world"))
                .unwrap();
            // Drop the newline (*could* be implicit, see below).
            let (to_crdt_2, _) = ot_server
                .apply_editor_operation(rev_ed_delta_single(0, (1, 0), (2, 0), ""))
                .unwrap();

            assert_eq!(to_crdt_1, insert(5, " world"));
            assert_eq!(to_crdt_2, delete(12, 6));

            let mut ot_server2: OTServer = OTServer::new(content.to_string());
            let to_2nd_editor = ot_server2.apply_crdt_change(&to_crdt_1);
            let to_2nd_editor_2 = ot_server2.apply_crdt_change(&to_crdt_2);

            assert_eq!(
                to_2nd_editor.unwrap(),
                rev_ed_delta_single(0, (0, 5), (0, 5), " world")
            );
            // If the content would be "hello\nworld", without a final newline, the following delta
            // would not correctly "drop" the implicit newline.
            // For details, check out ../../docs/decisions/02-working-with-vims-eol-behavior.md.
            assert_eq!(
                to_2nd_editor_2.unwrap(),
                rev_ed_delta_single(0, (1, 0), (2, 0), "")
            );
            assert_eq!(ot_server.current_content(), ot_server2.current_content());
        }
    }

    mod ot_server_internal_state {
        use super::*;

        fn dummy_insert(at: usize) -> TextDelta {
            insert(at, "foo")
        }

        #[test]
        fn crdt_change_increases_revision() {
            let mut ot_server: OTServer = OTServer::new("foobar".to_string());
            ot_server.apply_crdt_change(&dummy_insert(2)).unwrap();
            assert_eq!(ot_server.core.daemon_revision, 1);
            assert_eq!(ot_server.core.editor_revision, 0);
        }

        #[test]
        fn editor_operation_tracks_revision() {
            let mut ot_server: OTServer = OTServer::new("foobar".to_string());
            ot_server
                .apply_editor_operation(rev_ed_delta_single(0, (0, 0), (0, 0), "x"))
                .unwrap();
            assert_eq!(ot_server.core.editor_revision, 1);
            assert_eq!(ot_server.core.daemon_revision, 0);
        }

        #[test]
        fn editor_revision_from_the_future_is_rejected() {
            let mut ot_server: OTServer = OTServer::new("foobar".to_string());
            assert!(
                ot_server
                    .apply_editor_operation(rev_ed_delta_single(1, (0, 0), (0, 0), "x"))
                    .is_err()
            );
            assert_eq!(ot_server.current_content(), "foobar");
        }

        #[test]
        fn editor_revision_already_processed_is_rejected() {
            let mut ot_server: OTServer = OTServer::new("foobar".to_string());
            ot_server.apply_crdt_change(&dummy_insert(2)).unwrap();
            ot_server
                .apply_editor_operation(rev_ed_delta_single(1, (0, 0), (0, 0), "x"))
                .unwrap();
            // The queue is now empty, so revision 0 asks for one more queued op than we have.
            assert!(
                ot_server
                    .apply_editor_operation(rev_ed_delta_single(0, (0, 0), (0, 0), "y"))
                    .is_err()
            );
            assert_eq!(ot_server.current_content(), "xfofooobar");
        }

        #[test]
        fn crdt_change_that_does_not_fit_is_rejected_without_mutation() {
            let mut ot_server: OTServer = OTServer::new("foo".to_string());
            assert!(ot_server.apply_crdt_change(&delete(10, 2)).is_err());
            assert!(ot_server.apply_crdt_change(&insert(10, "x")).is_err());
            let mut overshooting_retain = TextDelta::default();
            overshooting_retain.retain(10);
            assert!(ot_server.apply_crdt_change(&overshooting_retain).is_err());
            assert_eq!(ot_server.core.daemon_revision, 0);
            assert_eq!(ot_server.core.editor_queue, vec![]);
            assert_eq!(ot_server.operations, vec![]);
            assert_eq!(ot_server.current_content(), "foo");
        }

        #[test]
        fn crdt_change_tracks_in_queue() {
            let mut ot_server: OTServer = OTServer::new("foobar".to_string());
            ot_server.apply_crdt_change(&dummy_insert(2)).unwrap();
            assert_eq!(ot_server.core.editor_queue, vec![dummy_insert(2).into()]);
        }

        #[test]
        fn editor_operation_reduces_editor_queue() {
            let mut ot_server: OTServer = OTServer::new("xx".to_string());

            ot_server.apply_crdt_change(&dummy_insert(2)).unwrap();
            ot_server.apply_crdt_change(&dummy_insert(5)).unwrap();
            ot_server.apply_crdt_change(&dummy_insert(8)).unwrap();
            assert_eq!(ot_server.core.editor_queue.len(), 3);

            ot_server
                .apply_editor_operation(rev_ed_delta_single(1, (0, 2), (0, 2), "foo"))
                .unwrap();
            // we have already seen one op, so now the queue has only 2 left, joined into one.
            assert_eq!(ot_server.core.editor_queue.len(), 1);
            assert_eq!(ot_server.core.daemon_revision, 2);
        }

        #[test]
        fn replace_single_character() {
            let mut ot_server: OTServer = OTServer::new("hello".into());

            let (to_crdt, _to_editor) = ot_server
                .apply_editor_operation(rev_ed_delta_single(0, (0, 1), (0, 2), "u"))
                .unwrap();

            let mut expected = TextDelta::default();
            expected.retain(1);
            expected.insert("u");
            expected.delete(1);

            assert_eq!(expected, to_crdt);
            //assert_eq!(Vec::, to_editor);

            assert_eq!(ot_server.current_content(), "hullo");
            assert_eq!(ot_server.core.last_confirmed_editor_content, "hullo");
        }
    }

    mod operational_transform_internals {
        use operational_transform::Operation;

        use super::*;

        fn ot_insert(at: usize, s: &str) -> OperationSeq {
            let mut op_seq = OperationSeq::default();
            op_seq.retain(at as u64);
            op_seq.insert(s);
            op_seq
        }

        fn ot_delete(from: usize, length: usize) -> OperationSeq {
            let mut op_seq = OperationSeq::default();
            op_seq.retain(from as u64);
            op_seq.delete(length as u64);
            op_seq
        }

        #[expect(clippy::needless_pass_by_value)] // only used in tests
        pub fn ot_compose(mut op1: OperationSeq, op2: OperationSeq) -> OperationSeq {
            if op1.target_len() < op2.base_len() {
                op1.retain((op2.base_len() - op1.target_len()) as u64);
            }
            op1.compose(&op2)
                .expect("Composition failed. Lengths messed up?")
        }

        #[test]
        fn transforms_operation_correctly() {
            let mut ours = vec![ot_insert(0, "foo"), ot_insert(3, "foo")];
            // an insert at the same position as the first operation => clash.
            let theirs = ot_insert(0, "bar");
            let (theirs, ours_prime) = transform_through_operations(theirs, &ours);
            // expect the insert to be moved to the end
            assert_eq!(theirs, ot_insert(6, "bar"));
            // check that ours hasn't changed (besides retains that had to be inserted)
            ours[0].retain(3);
            ours[1].retain(3);
            assert_eq!(ours_prime, ours);
        }

        #[test]
        fn transforms_operation_correctly_different_base_lengths() {
            let ours = vec![ot_insert(3, "foo")];
            let mut theirs = ot_insert(0, "bar");
            let (theirs_prime, ours_prime) = transform_through_operations(theirs.clone(), &ours);
            // position of the insert hasn't shifted, but we got a retain added.
            theirs.retain(6);
            assert_eq!(theirs, theirs_prime);
            assert_eq!(ours_prime, vec![ot_insert(6, "foo")]);
        }

        #[test]
        fn transforms_operation_correctly_splits_deletion() {
            let editor_op = ot_insert(2, "x");
            let unacknowledged_ops = vec![ot_delete(1, 3)];

            let (op_prime, queue_prime) =
                transform_through_operations(editor_op, &unacknowledged_ops);
            assert_eq!(op_prime, ot_insert(1, "x"));
            assert_eq!(
                queue_prime,
                vec![ot_compose(ot_delete(1, 1), ot_delete(2, 2))]
            );
        }

        /// The `axiom_tp1` of `ot_core.rs` (which `OtCore`'s proof assumes) for ops that fit
        /// the text, including shorter-than-text ops: TP1 and "the transformed ops fit". Also, any
        /// queue of them can be joined.
        #[test]
        fn tp1_axiom_holds_for_fitting_ops() {
            let mut state = 0x2545_f491_4f6c_dd1du64;
            let mut next = move |n: usize| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                (state % n as u64) as usize
            };
            let random_op = |next: &mut dyn FnMut(usize) -> usize, len: usize| {
                // consumes a prefix of the text of random length, so it may be shorter
                let mut op = OperationSeq::default();
                let mut left = next(len + 1);
                while left > 0 {
                    let n = 1 + next(left);
                    match next(3) {
                        0 => op.retain(n as u64),
                        1 => op.delete(n as u64),
                        _ => {
                            op.insert("ab");
                            continue;
                        }
                    }
                    left -= n;
                }
                if next(2) == 0 {
                    op.insert("x");
                }
                op
            };
            for _ in 0..3000 {
                let len = next(12);
                let doc: String = "abcdefghijkl".chars().take(len).collect();
                let m = random_op(&mut next, len);
                let t = random_op(&mut next, len);
                assert!(OperationSeq::fits_in(&doc, &m) && OperationSeq::fits_in(&doc, &t));
                let (m2, t2) = <OperationSeq as OtOp>::transform(&m, &t);
                let after_m = <OperationSeq as OtOp>::apply(&doc, &m);
                let after_t = <OperationSeq as OtOp>::apply(&doc, &t);
                assert!(OperationSeq::fits_in(&after_m, &t2), "{doc:?} {m:?} {t:?}");
                assert!(OperationSeq::fits_in(&after_t, &m2), "{doc:?} {m:?} {t:?}");
                assert_eq!(
                    <OperationSeq as OtOp>::apply(&after_m, &t2),
                    <OperationSeq as OtOp>::apply(&after_t, &m2),
                    "{doc:?} {m:?} {t:?}"
                );
                let mut server = OTServer::new(doc);
                for op in [m, t2] {
                    server.core.crdt_change(op).expect("fits");
                }
                let len = server.current_content().chars().count();
                let last = random_op(&mut next, len);
                server.core.crdt_change(last).expect("fits");
                let before = format!("{:?}", server.core);
                server.join_queue();
                assert_eq!(server.core.editor_queue.len(), 1, "{before}");
            }
        }

        #[test]
        fn ot_transform_does_what_we_think() {
            let mut a = OperationSeq::default();
            let mut b = OperationSeq::default();
            let mut c = OperationSeq::default();

            a.retain(2);
            a.insert("x");
            a.retain(1);

            b.retain(1);
            b.delete(2);

            // similar to a, but other character.
            c.retain(2);
            c.insert("y");
            c.retain(1);

            let (a_prime, b_prime) = a
                .transform(&b)
                .expect("Transform failed. Do the lengths fit?");
            assert_eq!(
                a_prime.ops(),
                vec![Operation::Retain(1), Operation::Insert("x".to_string())]
            );
            assert_eq!(
                b_prime.ops(),
                vec![
                    Operation::Retain(1),
                    Operation::Delete(1),
                    Operation::Retain(1),
                    Operation::Delete(1)
                ]
            );

            // With inserts at the same position,
            // the operation that is transformed is applied "after" the other one.
            // If you want it the other way around, you'll need to swap a and c.
            let (a_prime, c_prime) = a
                .transform(&c)
                .expect("Transform failed. Do the lengths fit?");
            assert_eq!(
                a_prime.ops(),
                vec![
                    Operation::Retain(2),
                    Operation::Insert("x".to_string()),
                    Operation::Retain(2)
                ]
            );
            assert_eq!(
                c_prime.ops(),
                vec![
                    Operation::Retain(3),
                    Operation::Insert("y".to_string()),
                    Operation::Retain(1)
                ]
            );
        }
    }
}
