// (authored by agents) tv3: one shared path (no editor has it open, not excluded) while git runs and at
// finish_git, daemon.rs. Paths are independent here: every step below reads/writes only this path.
// Modelled: any number of received changes to the path (sync messages, conflict copies) and any number
// of git writes/deletes of the file, then finish_git: retry_removals, read_current_content_from_dir
// (merge of outside writes, removal of files missing on disk), the deferred writes; writes and removals
// may fail (re-queued). Not modelled: flush_git_files (editor-open files only), the MergeBack race inside
// remove_disk_file (needs a write racing the daemon between two syscalls), bytes vs text (abstract V).
use vstd::prelude::*;
verus! {

pub type V = Seq<int>;
pub struct S { pub cache: Option<V>, pub disk: Option<V>, pub rec: Option<V>, pub w: bool, pub r: bool }
pub enum Ev { Peer(Option<V>), Git(Option<V>) }

// merge_disk_content's three-way merge result (MergePlan::ThreeWay / take outside). ASSUMED: with no
// shared change since the record (shared == base), the result is the outside text (diff/transform of an
// identity; see checked_diff + transform in daemon.rs).
pub uninterp spec fn merge3(base: Option<V>, shared: Option<V>, outside: V) -> V;
#[verifier::external_body]
pub proof fn axiom_merge_id(b: Option<V>, o: V) ensures merge3(b, b, o) == o {}
// no shared text: not MergePlan::ThreeWay, `desired = new_content`
#[verifier::external_body]
pub proof fn axiom_merge_none(b: Option<V>, o: V) ensures merge3(b, None, o) == o {}

pub open spec fn ev(s: S, e: Ev) -> S {
    match e {
        // FileChange/FileBytes/rewrite/conflict copy -> write_file -> deferred_writes;
        // unowned FileRemoval without the file -> deferred_removals
        Ev::Peer(v) => if v is Some { S { cache: v, w: true, ..s } } else { S { cache: v, r: true, ..s } },
        Ev::Git(x) => S { disk: x, ..s },
    }
}
pub open spec fn evs(s: S, es: Seq<Ev>) -> S decreases es.len() {
    if es.len() == 0 { s } else { evs(ev(s, es[0]), es.drop_first()) }
}

// merge_disk_content(new): Unchanged if rec == new; AdoptShared if shared == new; else merge, rec := new
pub open spec fn merge(s: S, new: V) -> S {
    if s.rec == Some(new) { s }
    else if s.cache == Some(new) { S { rec: Some(new), ..s } }
    else { S { cache: Some(merge3(s.rec, s.cache, new)), rec: Some(new), ..s } }
}
// file_created_or_changed (git no longer running); disk None -> file_removed (deferred_writes already taken)
pub open spec fn fcc(s: S, wpend: bool) -> S {
    if s.r && s.cache is None { s }
    else { match s.disk {
        Some(x) => merge(s, x),
        None => if wpend && s.rec is None { s } else { S { cache: None, rec: None, ..s } },
    } }
}
pub open spec fn retry_removals(s: S, rfail: bool) -> S {
    if !s.r { s } else {
        let s = S { r: false, ..s };
        if s.cache is Some { s }
        else if s.disk is Some && s.disk != s.rec { merge(s, s.disk->Some_0) }
        else if rfail { S { r: true, ..s } }   // removal failed and the file is still there: deferred again
        else { S { disk: None, rec: None, ..s } }
    }
}
pub open spec fn read_dir(s: S) -> S {
    // first loop: files on disk
    let s1 = if s.disk is Some { fcc(s, s.w) } else { s };
    // second loop: shared files missing on disk are removed, unless a write is pending for a file never written
    if s1.cache is Some && !(s1.w && s1.rec is None) && s1.disk is None { S { cache: None, rec: None, ..s1 } } else { s1 }
}
pub open spec fn write(s: S, wfail: bool) -> S {
    if !s.w { s } else {
        let s = S { w: false, ..s };
        let s = if s.rec is Some { fcc(s, false) } else { s };
        match s.cache {
            None => s,
            Some(c) => if wfail { S { w: true, ..s } } else { S { disk: Some(c), rec: Some(c), ..s } },
        }
    }
}
pub open spec fn finish(s: S, rfail: bool, wfail: bool) -> S { write(read_dir(retry_removals(s, rfail)), wfail) }

pub open spec fn idle(s: S) -> bool { s.cache == s.disk && s.rec == s.disk && !s.w && !s.r }
// while git runs: cache moved only with a pending write/removal; rec is what the daemon last wrote
pub open spec fn ginv(s: S, d0: Option<V>) -> bool {
    &&& s.rec == d0
    &&& (s.cache != d0 ==> (s.w || s.r))
    &&& (s.cache is Some && !s.w ==> s.cache == d0)
    &&& (s.cache is None && !s.r ==> s.cache == d0)
}
proof fn evs_inv(s: S, es: Seq<Ev>, d0: Option<V>)
    requires ginv(s, d0), ensures ginv(evs(s, es), d0), decreases es.len(),
{ if es.len() > 0 { evs_inv(ev(s, es[0]), es.drop_first(), d0); } }

/// Any number of received changes and git writes, then finish_git: the disk equals the shared content
/// unless a failed write/removal is queued again; and if git left the file as it was, finish_git keeps the
/// received content (no received change is lost).
pub proof fn finish_git_correct(s0: S, es: Seq<Ev>, rfail: bool, wfail: bool)
    requires idle(s0),
    ensures ({
        let s = evs(s0, es);
        let f = finish(s, rfail, wfail);
        &&& (f.disk == f.cache || f.w || f.r)
        &&& (s.disk == s0.disk ==> f.cache == s.cache)
    }),
{
    evs_inv(s0, es, s0.disk);
    let s = evs(s0, es);
    if let Some(x) = s.disk { axiom_merge_id(s.rec, x); axiom_merge_none(s.rec, x); }
    let s1 = retry_removals(s, rfail);
    if let Some(x) = s1.disk { axiom_merge_id(s1.rec, x); }
    let s2 = read_dir(s1);
    if let Some(x) = s2.disk { axiom_merge_id(s2.rec, x); }
    let f = finish(s, rfail, wfail);
    assert(f.disk == f.cache || f.w || f.r);
    assert(s.disk == s0.disk ==> f.cache == s.cache);
}

fn main() {}
}
