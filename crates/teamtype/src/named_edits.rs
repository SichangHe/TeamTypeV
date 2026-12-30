// SPDX-FileCopyrightText: 2026 TeamTypeV contributors
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Which connection may add to which editor session, for an editor whose connection ended before the
//! answers to its edits came: sending them again would insert them twice.
//!
//! An editor names each `open` with a `session`, and its edits of that session 1, 2, 3 and so on.
//! How far each session is applied is saved with the document (`Files::applied`), so a daemon that
//! starts anew still knows it. Who may go on is in memory: every connection ends with the daemon.

use std::collections::HashMap;

/// More than files open in editors and edits cut off since. About 100 bytes each.
const MAX_SESSIONS: usize = 10_000;

struct Session<File> {
    file: File,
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

/// Sessions that nobody will ask about any more: the store may forget them.
pub type Forgotten = Vec<String>;

impl<File: PartialEq> NamedEdits<File> {
    pub fn new() -> Self {
        Self {
            sessions: HashMap::new(),
            n_opened: 0,
        }
    }

    /// Whether `open` may start the session, which the store knows or not. A name serves once: an
    /// `open` that waited unread while another connection asked about its session must not bring its
    /// edits after the answer.
    pub fn may_open(&self, session: &str, is_known: bool) -> bool {
        !is_known && !self.sessions.contains_key(session)
    }

    /// The file was opened. The editor now has the answers about earlier sessions of this file that
    /// it asked for, as it opens a file only after them.
    pub fn opened(&mut self, session: &str, file: File, editor: usize) -> Forgotten {
        let mut forgotten = self.forget(|s| s.asker == Some(editor) && s.file == file);
        forgotten.extend(self.add(session, file, Some(editor), None));
        forgotten
    }

    /// Whether edit `n` is the next one of its session, of which `last` is applied, from the
    /// connection that opened it.
    pub fn may_edit(
        &self,
        session: &str,
        n: u64,
        last: Option<u64>,
        file: &File,
        editor: usize,
    ) -> bool {
        self.sessions.get(session).is_some_and(|s| {
            s.owner == Some(editor)
                && s.file == *file
                && last.and_then(|last| last.checked_add(1)) == Some(n)
        })
    }

    /// The newest session of the file that the connection may add to.
    pub fn session_of(&self, file: &File, editor: usize) -> Option<String> {
        let own =
            (self.sessions.iter()).filter(|(_, s)| s.owner == Some(editor) && s.file == *file);
        own.max_by_key(|(_, s)| s.age).map(|(name, _)| name.clone())
    }

    /// Somebody asks how far the session is applied: from now on it takes no more edits.
    pub fn asked(&mut self, session: &str, file: File, editor: usize) -> Forgotten {
        if let Some(s) = self.sessions.get_mut(session) {
            s.asker = Some(editor);
            s.owner = None;
            return vec![];
        }
        self.add(session, file, None, Some(editor))
    }

    /// The editor closed the file, so it has the answers to all its edits.
    pub fn closed(&mut self, file: &File, editor: usize) -> Forgotten {
        self.forget(|s| s.owner == Some(editor) && s.file == *file)
    }

    fn forget(&mut self, is_over: impl Fn(&Session<File>) -> bool) -> Forgotten {
        let over = self.sessions.extract_if(|_, session| is_over(session));
        over.map(|(name, _)| name).collect()
    }

    fn add(
        &mut self,
        session: &str,
        file: File,
        owner: Option<usize>,
        asker: Option<usize>,
    ) -> Forgotten {
        let mut forgotten = vec![];
        if self.sessions.len() >= MAX_SESSIONS
            && let Some(oldest) = self
                .sessions
                .iter()
                .min_by_key(|(_, s)| s.age)
                .map(|(name, _)| name.clone())
        {
            self.sessions.remove(&oldest);
            forgotten.push(oldest);
        }
        self.n_opened += 1;
        let session_state = Session {
            file,
            owner,
            asker,
            age: self.n_opened,
        };
        self.sessions.insert(session.to_owned(), session_state);
        forgotten
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const NONE: [String; 0] = [];

    const OLD: usize = 1;
    const NEW: usize = 2;

    fn opened() -> NamedEdits<&'static str> {
        let mut named = NamedEdits::new();
        assert_eq!(named.opened("s", "file", OLD), NONE);
        assert!(named.may_edit("s", 1, Some(0), &"file", OLD));
        named
    }

    #[test]
    fn only_the_next_edit_of_the_file_from_the_same_connection_is_taken() {
        let named = opened();
        for (session, n, last, file, editor) in [
            ("s", 2, Some(2), "file", OLD),
            ("s", 4, Some(2), "file", OLD),
            ("s", 3, Some(2), "other", OLD),
            ("s", 3, Some(2), "file", NEW),
            ("t", 1, None, "file", OLD),
        ] {
            assert!(!named.may_edit(session, n, last, &file, editor), "{n}");
        }
        assert!(named.may_edit("s", 3, Some(2), &"file", OLD));
    }

    #[test]
    fn after_the_question_nothing_more_arrives_until_it_is_forgotten() {
        let mut named = opened();
        assert_eq!(named.asked("s", "file", NEW), NONE);
        assert!(!named.may_edit("s", 1, Some(0), &"file", OLD));
        assert!(!named.may_edit("s", 1, Some(0), &"file", NEW));
        assert!(!named.may_open("s", true) && !named.may_open("s", false));
        assert_eq!(named.opened("t", "file", NEW), ["s"]);
        assert!(named.may_open("s", false));
    }

    /// Whether known from an earlier run or not at all.
    #[test]
    fn an_open_that_comes_after_the_question_about_it_is_refused() {
        let mut named = NamedEdits::new();
        assert!(named.may_open("s", false) && !named.may_open("s", true));
        assert_eq!(named.asked("s", "file", NEW), NONE);
        assert!(!named.may_open("s", false));
    }

    #[test]
    fn closing_forgets_only_the_own_session_of_the_file() {
        let mut named = opened();
        assert_eq!(named.closed(&"other", OLD), NONE);
        assert_eq!(named.closed(&"file", NEW), NONE);
        assert_eq!(named.closed(&"file", OLD), ["s"]);
        assert!(named.may_open("s", false));
    }

    #[test]
    fn the_oldest_sessions_go_first() {
        let mut named = NamedEdits::new();
        for i in 0..MAX_SESSIONS {
            assert_eq!(named.opened(&i.to_string(), "file", OLD), NONE);
        }
        assert_eq!(named.opened("last", "file", OLD), ["0"]);
        assert!(!named.may_open("1", false));
    }
}
