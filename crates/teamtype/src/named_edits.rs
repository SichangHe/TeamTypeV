// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Which edits of an editor the document has, for an editor whose connection ended before the
//! answers came: sending them again would insert them twice.
//!
//! An editor names each `open` with a `session`, and its edits of that session 1, 2, 3 and so on.
//! Kept in memory only: a daemon that starts anew knows no session.

use std::collections::HashMap;

/// More than files open in editors and edits cut off since. About 100 bytes each.
const MAX_SESSIONS: usize = 10_000;

struct Session<File> {
    file: File,
    /// The number of the last edit that the document has; none if the session was asked about
    /// before it was known.
    last: Option<u64>,
    /// The connection that may add edits; none once the session was asked about.
    owner: Option<usize>,
    /// Who asked about it last.
    asker: Option<usize>,
    /// Rises with every new session.
    age: u64,
}

pub struct NamedEdits<File> {
    sessions: HashMap<String, Session<File>>,
    n_opened: u64,
}

impl<File: PartialEq> NamedEdits<File> {
    pub fn new() -> Self {
        Self {
            sessions: HashMap::new(),
            n_opened: 0,
        }
    }

    /// Whether `open` may start the session. A name serves once: an `open` that waited unread while
    /// another connection asked about its session must not bring its edits after the answer.
    pub fn may_open(&self, session: &str) -> bool {
        !self.sessions.contains_key(session)
    }

    /// The file was opened. The editor now has the answers about earlier sessions of this file that
    /// it asked for, as it opens a file only after them.
    pub fn opened(&mut self, session: &str, file: File, editor: usize) {
        self.sessions
            .retain(|_, s| s.asker != Some(editor) || s.file != file);
        self.add(session, file, Some(0), Some(editor), None);
    }

    /// Whether edit `n` is the next one of its session, from the connection that opened it.
    pub fn may_edit(&self, session: &str, n: u64, file: &File, editor: usize) -> bool {
        self.sessions.get(session).is_some_and(|s| {
            s.owner == Some(editor)
                && s.file == *file
                && s.last.and_then(|last| last.checked_add(1)) == Some(n)
        })
    }

    /// The document has edit `n`, which `may_edit` allowed.
    pub fn edited(&mut self, session: &str, n: u64) {
        if let Some(s) = self.sessions.get_mut(session) {
            s.last = Some(n);
        }
    }

    /// The last edit of the session that the document has, or none if the session is not known.
    /// From now on it takes no more edits.
    pub fn applied(&mut self, session: &str, file: File, editor: usize) -> Option<u64> {
        if let Some(s) = self.sessions.get_mut(session) {
            s.asker = Some(editor);
            s.owner = None;
            return s.last;
        }
        self.add(session, file, None, None, Some(editor));
        None
    }

    /// The editor closed the file and needs its answers no more.
    pub fn closed(&mut self, file: &File, editor: usize) {
        self.sessions
            .retain(|_, s| s.owner != Some(editor) || s.file != *file);
    }

    fn add(
        &mut self,
        session: &str,
        file: File,
        last: Option<u64>,
        owner: Option<usize>,
        asker: Option<usize>,
    ) {
        if self.sessions.len() >= MAX_SESSIONS
            && let Some(oldest) = self
                .sessions
                .iter()
                .min_by_key(|(_, s)| s.age)
                .map(|(name, _)| name.clone())
        {
            self.sessions.remove(&oldest);
        }
        self.n_opened += 1;
        let age = self.n_opened;
        self.sessions.insert(
            session.to_owned(),
            Session {
                file,
                last,
                owner,
                asker,
                age,
            },
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OLD: usize = 1;
    const NEW: usize = 2;

    fn with_edits(n_edits: u64) -> NamedEdits<&'static str> {
        let mut named = NamedEdits::new();
        named.opened("s", "file", OLD);
        for n in 1..=n_edits {
            assert!(named.may_edit("s", n, &"file", OLD));
            named.edited("s", n);
        }
        named
    }

    #[test]
    fn only_the_next_edit_of_the_file_and_connection_is_taken() {
        let named = with_edits(2);
        for (n, file, editor) in [
            (2, "file", OLD),
            (4, "file", OLD),
            (0, "file", OLD),
            (3, "other", OLD),
            (3, "file", NEW),
        ] {
            assert!(!named.may_edit("s", n, &file, editor));
        }
        assert!(named.may_edit("s", 3, &"file", OLD));
        assert!(!named.may_edit("unknown", 1, &"file", OLD));
    }

    #[test]
    fn once_asked_about_a_session_stays_as_answered() {
        for n_edits in [0, 2] {
            let mut named = with_edits(n_edits);
            assert_eq!(named.applied("s", "file", NEW), Some(n_edits));
            assert!(!named.may_edit("s", n_edits + 1, &"file", OLD));
            assert!(!named.may_open("s"));
        }
    }

    #[test]
    fn an_answer_that_was_lost_too_can_be_asked_for_again() {
        let mut named = with_edits(2);
        assert_eq!(named.applied("s", "file", NEW), Some(2));
        assert_eq!(named.applied("s", "file", 3), Some(2));
        named.opened("t", "file", 3);
        assert!(named.may_open("s"), "forgotten");
    }

    #[test]
    fn an_open_that_comes_after_the_question_about_it_is_refused() {
        let mut named = NamedEdits::new();
        assert_eq!(named.applied("s", "file", NEW), None);
        assert!(!named.may_open("s"));
        assert_eq!(named.applied("s", "file", NEW), None);
    }

    #[test]
    fn closing_forgets_only_the_own_session_of_the_file() {
        let mut named = with_edits(1);
        named.closed(&"other", OLD);
        named.closed(&"file", NEW);
        assert!(named.may_edit("s", 2, &"file", OLD));
        named.closed(&"file", OLD);
        assert!(named.may_open("s"));
    }

    #[test]
    fn the_oldest_sessions_go_first() {
        let mut named = NamedEdits::new();
        for i in 0..=MAX_SESSIONS {
            named.opened(&i.to_string(), "file", OLD);
        }
        assert_eq!(named.sessions.len(), MAX_SESSIONS);
        assert!(named.may_open("0") && !named.may_open("1"));
    }
}
