// (authored by agents) Verus model of document.rs cache maintenance (receive_sync_message_log_patches)
use vstd::prelude::*;
verus! {

pub type Path = nat;
pub enum Entry { Text(Seq<int>), Bytes(Seq<int>) }
pub type View = Map<Path, Entry>;

pub open spec fn get(m: View, p: Path) -> Option<Entry> {
    if m.dom().contains(p) { Some(m[p]) } else { None }
}
pub open spec fn is_txt(m: View, p: Path) -> bool {
    m.dom().contains(p) && m[p] is Text
}
/// text of p, "" if p is absent or bytes (what the cache code does for FileChange on a missing/bytes entry)
pub open spec fn txt(m: View, p: Path) -> Seq<int> {
    if is_txt(m, p) { m[p]->Text_0 } else { Seq::empty() }
}
pub open spec fn rep(t: Seq<int>, i: int, n: int, s: Seq<int>) -> Seq<int> {
    t.subrange(0, i) + s + t.subrange(i + n, t.len() as int)
}
pub open spec fn rep_ok(t: Seq<int>, i: int, n: int) -> bool {
    0 <= i && 0 <= n && i + n <= t.len()
}

/// Abstract Automerge patch, already in the shape types.rs accepts
/// (PutText = PutMap(Text) incl. the replaced_text_objects_as_puts rewrite; Conflict = Conflict).
pub enum Patch {
    PutText(Path),
    PutBytes(Path, Seq<int>),
    Delete(Path),
    Splice(Path, int, Seq<int>),
    DelSeq(Path, int, int),
    Conflict(Path),
}

/// ASSUMED semantics of a patch (Automerge patch log replayed on the previous visible state).
pub open spec fn step_view(v: View, pt: Patch) -> Option<View> {
    match pt {
        Patch::PutText(p) => Some(v.insert(p, Entry::Text(Seq::empty()))),
        Patch::PutBytes(p, b) => Some(v.insert(p, Entry::Bytes(b))),
        Patch::Delete(p) => Some(v.remove(p)),
        Patch::Splice(p, i, s) =>
            if is_txt(v, p) && rep_ok(txt(v, p), i, 0) {
                Some(v.insert(p, Entry::Text(rep(txt(v, p), i, 0, s))))
            } else { None },
        Patch::DelSeq(p, i, n) =>
            if is_txt(v, p) && rep_ok(txt(v, p), i, n) {
                Some(v.insert(p, Entry::Text(rep(txt(v, p), i, n, Seq::empty()))))
            } else { None },
        Patch::Conflict(_) => Some(v),
    }
}

pub open spec fn replay(v: View, ps: Seq<Patch>) -> Option<View>
    decreases ps.len(),
{
    if ps.len() == 0 { Some(v) } else {
        match step_view(v, ps[0]) {
            Some(v1) => replay(v1, ps.drop_first()),
            None => None,
        }
    }
}

/// Cache update performed by the Rust code for one effect; `f` is the document AFTER the whole
/// message (the code consults text_obj(path) on the final document for FileRemoval).
pub open spec fn gfin(f: View, p: Path) -> Option<Entry> {
    if is_txt(f, p) { Some(Entry::Text(Seq::empty())) } else { None }
}
pub open spec fn cache_set(c: View, p: Path, o: Option<Entry>) -> View {
    match o { Some(e) => c.insert(p, e), None => c.remove(p) }
}
pub open spec fn cache_step(c: View, f: View, pt: Patch) -> View {
    match pt {
        Patch::PutText(p) => cache_set(c, p, gfin(f, p)),
        Patch::Delete(p) => cache_set(c, p, gfin(f, p)),
        Patch::PutBytes(p, b) => c.insert(p, Entry::Bytes(b)),
        Patch::Splice(p, i, s) => c.insert(p, Entry::Text(rep(txt(c, p), i, 0, s))),
        Patch::DelSeq(p, i, n) => c.insert(p, Entry::Text(rep(txt(c, p), i, n, Seq::empty()))),
        Patch::Conflict(_) => c,
    }
}
/// The delta applied to the cache text must fit (else the Rust code panics).
pub open spec fn cache_fits(c: View, pt: Patch) -> bool {
    match pt {
        Patch::Splice(p, i, _) => rep_ok(txt(c, p), i, 0),
        Patch::DelSeq(p, i, n) => rep_ok(txt(c, p), i, n),
        _ => true,
    }
}

pub open spec fn rel_at(c: View, v: View, f: View, p: Path) -> bool {
    get(c, p) == get(v, p)
    || (get(c, p) == gfin(f, p)
        && (get(v, p) is None || get(v, p) == Some(Entry::Text(Seq::<int>::empty()))))
}
pub open spec fn rel(c: View, v: View, f: View) -> bool {
    forall|p: Path| #[trigger] rel_at(c, v, f, p)
}

pub proof fn step_preserves(c: View, v: View, f: View, pt: Patch)
    requires rel(c, v, f), step_view(v, pt) is Some,
    ensures
        cache_fits(c, pt),
        rel(cache_step(c, f, pt), step_view(v, pt)->Some_0, f),
{
    let v1 = step_view(v, pt)->Some_0;
    let c1 = cache_step(c, f, pt);
    // the text of c at the touched path equals that of v (both absent/empty or equal)
    match pt {
        Patch::Splice(p, _, _) | Patch::DelSeq(p, _, _) => {
            assert(rel_at(c, v, f, p));
            assert(txt(c, p) == txt(v, p));
        }
        _ => {}
    }
    assert forall|q: Path| #[trigger] rel_at(c1, v1, f, q) by {
        assert(rel_at(c, v, f, q));
        match pt {
            Patch::PutText(p) | Patch::Delete(p) => {
                if q == p {
                    if is_txt(f, p) { assert(get(c1, q) == get(v1, q) || true); }
                }
            }
            Patch::Splice(p, i, s) => {
                if q == p { assert(get(c1, q) == get(v1, q)); }
            }
            Patch::DelSeq(p, i, n) => {
                if q == p { assert(get(c1, q) == get(v1, q)); }
            }
            _ => {}
        }
    }
}

/// Final theorem: if the cache starts equal to the document, then after the cache is updated with
/// every effect of a message whose patches replay to f, the cache equals f.
pub proof fn replay_preserves(c: View, v: View, f: View, ps: Seq<Patch>)
    requires rel(c, v, f), replay(v, ps) == Some(f),
    ensures forall|p: Path| #[trigger] get(fold_cache(c, f, ps), p) == get(f, p),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert forall|p: Path| #[trigger] get(c, p) == get(f, p) by {
            assert(rel_at(c, f, f, p));
        }
    } else {
        let v1 = step_view(v, ps[0])->Some_0;
        step_preserves(c, v, f, ps[0]);
        replay_preserves(cache_step(c, f, ps[0]), v1, f, ps.drop_first());
    }
}

pub open spec fn fold_cache(c: View, f: View, ps: Seq<Patch>) -> View
    decreases ps.len(),
{
    if ps.len() == 0 { c } else { fold_cache(cache_step(c, f, ps[0]), f, ps.drop_first()) }
}

pub open spec fn tpath(pt: Patch) -> Path {
    match pt {
        Patch::Splice(p, _, _) | Patch::DelSeq(p, _, _) | Patch::PutBytes(p, _)
        | Patch::PutText(p) | Patch::Delete(p) | Patch::Conflict(p) => p,
    }
}

fn main() {}
}
