// Order of saving and sending. Source modeled: daemon.rs `DocMessage::GenerateSyncMessage` (saves
// the document before generating a message), `persist`, and a restart (the document is the saved
// one). Versions count the document's changes; a restart merges what the files hold as new changes,
// so a change that a peer has and the restarted document lacks comes back as a second copy.
use vstd::prelude::*;
verus! {

pub struct S {
    pub doc: nat,   // changes in the running daemon's document (volatile)
    pub saved: nat, // changes in `.teamtypev/doc`
    pub sent: nat,  // changes a peer may have received
}

pub enum Step { Change, Save, Send, Crash }

pub open spec fn next(s: S, st: Step) -> S {
    match st {
        Step::Change => S { doc: s.doc + 1, ..s },
        Step::Save => S { saved: s.doc, ..s },
        // save first, then generate the message
        Step::Send => S { saved: s.doc, sent: s.doc, ..s },
        // the running document is lost; the saved one is loaded
        Step::Crash => S { doc: s.saved, ..s },
    }
}

pub open spec fn inv(s: S) -> bool {
    &&& s.sent <= s.saved
    &&& s.saved <= s.doc
}

proof fn lemma_init() ensures inv(S { doc: 0, saved: 0, sent: 0 }) {}

proof fn lemma_step(s: S, st: Step) requires inv(s) ensures inv(next(s, st)) {}

// Nothing a peer has is missing from the document a restart loads: no change comes back from the
// files as a second copy.
proof fn theorem_restart_keeps_what_was_sent(s: S)
    requires inv(s),
    ensures s.sent <= next(s, Step::Crash).doc,
{}

// Non-vacuity: a change, a send, another change, a crash: the sent change survives, the unsent one
// is lost (and was never sent).
proof fn witness() {
    let s0 = S { doc: 0, saved: 0, sent: 0 };
    let s1 = next(s0, Step::Change);
    let s2 = next(s1, Step::Send);
    let s3 = next(s2, Step::Change);
    let s4 = next(s3, Step::Crash);
    assert(s4.doc == 1 && s4.sent == 1 && s3.doc == 2);
}

} // verus!
fn main() {}
