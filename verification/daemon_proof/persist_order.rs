// Order of saving, sending and acknowledging (editor Edit saves before its reply; no message after a failed save; an unwritten pending record blocks saving). Source modeled: daemon.rs `DocMessage::GenerateSyncMessage` (saves
// the document before generating a message), `persist`, and a restart (the document is the saved
// one). Versions count the document's changes; a restart merges what the files hold as new changes,
// so a change that a peer has and the restarted document lacks comes back as a second copy.
use vstd::prelude::*;
verus! {

pub struct S {
    pub doc: nat,    // changes in the running daemon's document (volatile)
    pub saved: nat,  // changes in `.teamtypev/doc`
    pub sent: nat,   // changes a peer may have received
    pub acked: nat,  // changes an editor was told are stored
    pub unrec: bool, // a file changed on disk whose pending-writes record could not be written
    pub frozen: nat, // `saved` when that happened
}

pub enum Step { Change, Save, Send, Ack, FailRecord, Retry, Crash }

// `persist`: refuses while a pending record is unwritten (`record_unrecorded`), else saves.
pub open spec fn persisted(s: S) -> S {
    if s.unrec { s } else { S { saved: s.doc, ..s } }
}

pub open spec fn next(s: S, st: Step) -> S {
    match st {
        Step::Change => S { doc: s.doc + 1, ..s },
        Step::Save => persisted(s),
        // save first; generate the message only if the save worked
        Step::Send => {
            let p = persisted(s);
            if p.saved == p.doc { S { sent: p.doc, ..p } } else { p }
        }
        // editor Edit: save first; acknowledge only if the save worked
        Step::Ack => {
            let p = persisted(s);
            if p.saved == p.doc { S { acked: p.doc, ..p } } else { p }
        }
        Step::FailRecord => if s.unrec { s } else { S { unrec: true, frozen: s.saved, ..s } },
        Step::Retry => S { unrec: false, ..s },
        // the running document is lost; the saved one is loaded; the pending record is rescanned
        Step::Crash => S { doc: s.saved, unrec: false, ..s },
    }
}

pub open spec fn inv(s: S) -> bool {
    &&& s.sent <= s.saved
    &&& s.acked <= s.saved
    &&& s.saved <= s.doc
    &&& s.unrec ==> s.saved == s.frozen
}

proof fn lemma_init() ensures inv(S { doc: 0, saved: 0, sent: 0, acked: 0, unrec: false, frozen: 0 }) {}

proof fn lemma_step(s: S, st: Step) requires inv(s) ensures inv(next(s, st)) {}

// Nothing a peer has or an editor was told is stored is missing from the document a restart loads.
proof fn theorem_restart_keeps_what_was_sent(s: S)
    requires inv(s),
    ensures s.sent <= next(s, Step::Crash).doc, s.acked <= next(s, Step::Crash).doc,
{}

// While a pending record is unwritten, nothing is sent or acknowledged beyond what is saved.
proof fn theorem_unrecorded_gates_everything(s: S, st: Step)
    requires inv(s), s.unrec, st !== Step::Retry, st !== Step::Crash,
    ensures next(s, st).saved == s.saved, next(s, st).sent <= s.saved, next(s, st).acked <= s.saved,
{}

// Non-vacuity: a change, a send, another change, a crash: the sent change survives, the unsent one
// is lost (and was never sent).
proof fn witness() {
    let s0 = S { doc: 0, saved: 0, sent: 0, acked: 0, unrec: false, frozen: 0 };
    let s1 = next(s0, Step::Change);
    let s2 = next(s1, Step::Send);
    let s3 = next(s2, Step::Change);
    let s4 = next(s3, Step::FailRecord);
    let s5 = next(s4, Step::Ack); // refused: the document is not saved
    let s6 = next(s5, Step::Crash);
    assert(s2.sent == 1 && s5.acked == 0 && s6.doc == 1);
    let t = next(next(next(s3, Step::FailRecord), Step::Retry), Step::Ack);
    assert(t.acked == 2);
}

} // verus!
fn main() {}
