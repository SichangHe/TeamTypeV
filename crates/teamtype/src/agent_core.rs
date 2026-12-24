// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Pure core of the agent edit (`agent_edit.rs`), over texts as `Vec<char>`.
//!
//! Written in the Verus subset: this very file compiles with plain `cargo` (the `verus!` macro
//! erases the specs) and is verified by `verus`; see `verification/inplace/README.md`.
//! Offsets here count chars, as `Position::character` does (see `position_core.rs`).
//! The glue in `agent_edit.rs` converts `&str` <-> `Vec<char>`, turns results into messages,
//! and classifies the daemon's JSON messages into `Msg`.
use vstd::prelude::*;

verus! {

/// `pat` occurs in `text` starting at char `i`.
pub open spec fn occurs(text: Seq<char>, pat: Seq<char>, i: int) -> bool {
    0 <= i && i + pat.len() <= text.len() && text.subrange(i, i + pat.len()) =~= pat
}

/// Number of occurrences of `pat` in `text` starting before char `k`.
pub open spec fn count(text: Seq<char>, pat: Seq<char>, k: int) -> nat
    decreases k,
{
    if k <= 0 { 0 } else { count(text, pat, k - 1) + if occurs(text, pat, k - 1) { 1nat } else { 0nat } }
}

/// `text` with `len` chars at `start` replaced by `ins`.
pub open spec fn splice(text: Seq<char>, start: int, len: int, ins: Seq<char>) -> Seq<char> {
    text.subrange(0, start) + ins + text.subrange(start + len, text.len() as int)
}

/// Result of looking for the text an agent wants to replace.
pub enum Find {
    Empty,
    Missing,
    /// Occurs this many (>= 2) times.
    Many(usize),
    /// Occurs exactly once, at this char.
    Once(usize),
}

fn matches_at(text: &[char], pat: &[char], i: usize) -> (r: bool)
    ensures r == occurs(text@, pat@, i as int),
{
    let n = text.len();
    if i > n || pat.len() > n - i {
        return false;
    }
    let mut j: usize = 0;
    while j < pat.len()
        invariant
            i + pat@.len() <= text@.len(),
            n == text@.len(),
            j <= pat@.len(),
            forall|k: int| 0 <= k < j ==> text@[i + k] == pat@[k],
        decreases pat@.len() - j,
    {
        if text[i + j] != pat[j] {
            assert(text@.subrange(i as int, i + pat@.len())[j as int] != pat@[j as int]);
            return false;
        }
        j += 1;
    }
    assert(text@.subrange(i as int, i + pat@.len()) =~= pat@);
    true
}

proof fn count_le(text: Seq<char>, pat: Seq<char>, k: int)
    ensures count(text, pat, k) <= if k < 0 { 0 } else { k },
    decreases k,
{
    if k > 0 { count_le(text, pat, k - 1); }
}

/// Zero occurrences before `k` means none at any `j < k`.
proof fn count_zero(text: Seq<char>, pat: Seq<char>, k: int, j: int)
    requires count(text, pat, k) == 0, 0 <= j < k,
    ensures !occurs(text, pat, j),
    decreases k,
{
    if j < k - 1 { count_zero(text, pat, k - 1, j); }
}

/// `replace_once`'s decision: `Once(at)` iff `pat` is non-empty and occurs exactly once,
/// at `at`. Every char start is tried, as `char_indices` + `starts_with` does.
pub fn find_once(text: &[char], pat: &[char]) -> (r: Find)
    ensures
        r is Empty <==> pat@.len() == 0,
        pat@.len() > 0 ==> (r is Missing <==> count(text@, pat@, text@.len() as int) == 0),
        r matches Find::Many(n) ==> n >= 2 && n == count(text@, pat@, text@.len() as int),
        r matches Find::Once(at) ==> occurs(text@, pat@, at as int)
            && forall|j: int| j != at ==> !occurs(text@, pat@, j),
        pat@.len() > 0 && count(text@, pat@, text@.len() as int) == 1 ==> r is Once,
{
    if pat.is_empty() {
        return Find::Empty;
    }
    let mut n: usize = 0;
    let mut first: usize = 0;
    let mut i: usize = 0;
    while i < text.len()
        invariant
            pat@.len() > 0,
            i <= text@.len(),
            n == count(text@, pat@, i as int),
            n >= 1 ==> occurs(text@, pat@, first as int) && first < i,
            n == 1 ==> forall|j: int| 0 <= j < i && j != first ==> !occurs(text@, pat@, j),
        decreases text@.len() - i,
    {
        proof { count_le(text@, pat@, i as int); }
        if matches_at(text, pat, i) {
            if n == 0 {
                proof {
                    assert forall|j: int| 0 <= j < i implies !occurs(text@, pat@, j) by {
                        count_zero(text@, pat@, i as int, j);
                    }
                }
                first = i;
            }
            n += 1;
        }
        i += 1;
    }
    // `pat` is non-empty, so nothing starts at or after `text.len()`.
    if n == 0 {
        Find::Missing
    } else if n == 1 {
        Find::Once(first)
    } else {
        Find::Many(n)
    }
}

/// `text` with `len` chars at `start` replaced by `ins`.
pub fn splice_vec(text: &[char], start: usize, len: usize, ins: &[char]) -> (r: Vec<char>)
    requires start + len <= text@.len(),
    ensures r@ =~= splice(text@, start as int, len as int, ins@),
{
    let mut out: Vec<char> = Vec::new();
    let mut i: usize = 0;
    while i < start
        invariant i <= start, start + len <= text@.len(), out@ =~= text@.subrange(0, i as int),
        decreases start - i,
    {
        out.push(text[i]);
        i += 1;
    }
    let mut j: usize = 0;
    while j < ins.len()
        invariant
            j <= ins@.len(),
            out@ =~= text@.subrange(0, start as int) + ins@.subrange(0, j as int),
        decreases ins@.len() - j,
    {
        out.push(ins[j]);
        j += 1;
    }
    assert(ins@.subrange(0, j as int) =~= ins@);
    let n = text.len();
    let mut k: usize = start + len;
    while k < n
        invariant
            start + len <= k <= text@.len(), n == text@.len(),
            out@ =~= text@.subrange(0, start as int) + ins@
                + text@.subrange(start + len, k as int),
        decreases text@.len() - k,
    {
        out.push(text[k]);
        k += 1;
    }
    out
}

/// The single replacement turning `old` into `new`: `Some((p, d, s))` means "replace the `d`
/// chars of `old` at `p` by `new[p .. new.len() - s]`". `p` is the longest common prefix and
/// `s` the longest common suffix of the rests, so the replaced middle is as small as a
/// prefix/suffix split allows. `None` iff the texts are equal.
pub fn single_op(old: &[char], new: &[char]) -> (r: Option<(usize, usize, usize)>)
    ensures
        r is None <==> old@ =~= new@,
        r matches Some((p, d, s)) ==> {
            &&& p + d + s == old@.len() && p + s <= new@.len()
            // applying it to `old` yields `new` exactly
            &&& splice(old@, p as int, d as int, new@.subrange(p as int, new@.len() - s))
                =~= new@
            // everything outside the middle is kept
            &&& old@.subrange(0, p as int) =~= new@.subrange(0, p as int)
            &&& old@.subrange(p + d, old@.len() as int)
                =~= new@.subrange(new@.len() - s, new@.len() as int)
            // minimal: the prefix and suffix cannot be extended
            &&& (p == old@.len() || p == new@.len() || old@[p as int] != new@[p as int])
            &&& (p + s == old@.len() || p + s == new@.len()
                || old@[old@.len() - s - 1] != new@[new@.len() - s - 1])
            // non-empty
            &&& (d > 0 || p + s < new@.len())
        },
{
    let mut p: usize = 0;
    while p < old.len() && p < new.len() && old[p] == new[p]
        invariant
            p <= old@.len(), p <= new@.len(),
            old@.subrange(0, p as int) =~= new@.subrange(0, p as int),
        decreases old@.len() - p,
    {
        p += 1;
        assert(old@.subrange(0, p as int) =~= new@.subrange(0, p as int));
    }
    let mut s: usize = 0;
    while p + s < old.len() && p + s < new.len() && old[old.len() - s - 1] == new[new.len() - s - 1]
        invariant
            p + s <= old@.len(), p + s <= new@.len(),
            forall|k: int| old@.len() - s <= k < old@.len() ==> #[trigger] old@[k] == new@[k + new@.len() - old@.len()],
        decreases old@.len() - s,
    {
        s += 1;
    }
    assert(old@.subrange(old@.len() - s, old@.len() as int)
        =~= new@.subrange(new@.len() - s, new@.len() as int)) by {
        assert forall|k: int| 0 <= k < s implies #[trigger] old@.subrange(old@.len() - s, old@.len() as int)[k]
            == new@.subrange(new@.len() - s, new@.len() as int)[k] by {
            assert(old@[old@.len() - s + k] == new@[old@.len() - s + k + new@.len() - old@.len()]);
        }
    }
    let d = old.len() - p - s;
    if d == 0 && p + s == new.len() {
        assert(old@ =~= old@.subrange(0, p as int) + old@.subrange(p as int, old@.len() as int));
        assert(new@ =~= new@.subrange(0, p as int) + new@.subrange(p as int, new@.len() as int));
        return None;
    }
    assert(splice(old@, p as int, d as int, new@.subrange(p as int, new@.len() - s)) =~= new@);
    proof {
        if old@ =~= new@ {
            // then the prefix scan would have run to the end
            assert(p == old@.len());
        }
    }
    Some((p, d, s))
}

/// One daemon edit's range, resolved to chars: replace `len` chars at `start` by `ins`.
pub struct Op {
    pub start: usize,
    pub len: usize,
    pub ins: Vec<char>,
}

/// The ops, in order from op `i` on with the text cursor at `at`, fit `text` without overlap.
pub open spec fn fits(text: Seq<char>, ops: Seq<Op>, i: int, at: int) -> bool
    decreases ops.len() - i,
{
    if i >= ops.len() || i < 0 {
        at <= text.len()
    } else {
        at <= ops[i].start && ops[i].start + ops[i].len <= text.len()
            && fits(text, ops, i + 1, ops[i].start + ops[i].len)
    }
}

/// `text[at..]` with ops `i..` applied: untouched text between ops is copied unchanged.
pub open spec fn applied(text: Seq<char>, ops: Seq<Op>, i: int, at: int) -> Seq<char>
    decreases ops.len() - i,
{
    if i >= ops.len() || i < 0 {
        text.subrange(at, text.len() as int)
    } else {
        text.subrange(at, ops[i].start as int) + ops[i].ins@
            + applied(text, ops, i + 1, ops[i].start + ops[i].len)
    }
}

/// `apply_editor_delta`'s core: `ops` sorted by start (the glue sorts). `None` iff they
/// overlap or run past the end; otherwise every char outside the ranges is kept in order.
pub fn apply_ops(text: &[char], ops: &[Op]) -> (r: Option<Vec<char>>)
    ensures
        r is None <==> !fits(text@, ops@, 0, 0),
        r matches Some(out) ==> out@ =~= applied(text@, ops@, 0, 0),
{
    let mut out: Vec<char> = Vec::new();
    let mut at: usize = 0;
    let mut i: usize = 0;
    while i < ops.len()
        invariant
            i <= ops@.len(), at <= text@.len(),
            fits(text@, ops@, 0, 0) <==> fits(text@, ops@, i as int, at as int),
            fits(text@, ops@, 0, 0) ==> out@ + applied(text@, ops@, i as int, at as int)
                =~= applied(text@, ops@, 0, 0),
        decreases ops@.len() - i,
    {
        let start = ops[i].start;
        let len = ops[i].len;
        if start < at || len > text.len() || start > text.len() - len {
            return None;
        }
        let mut k = at;
        let ghost out0 = out@;
        while k < start
            invariant at <= k <= start, start <= text@.len(),
                out@ =~= out0 + text@.subrange(at as int, k as int),
            decreases start - k,
        {
            out.push(text[k]);
            k += 1;
        }
        let mut j: usize = 0;
        while j < ops[i].ins.len()
            invariant
                i < ops@.len(), j <= ops@[i as int].ins@.len(),
                out@ =~= out0 + text@.subrange(at as int, start as int)
                    + ops@[i as int].ins@.subrange(0, j as int),
            decreases ops@[i as int].ins@.len() - j,
        {
            out.push(ops[i].ins[j]);
            j += 1;
        }
        proof {
            assert(ops@[i as int].ins@.subrange(0, j as int) =~= ops@[i as int].ins@);
            if fits(text@, ops@, 0, 0) {
                assert(out0 + applied(text@, ops@, i as int, at as int) =~= out@
                    + applied(text@, ops@, i + 1, start + len));
            }
        }
        at = start + len;
        i += 1;
    }
    let mut k = at;
    let ghost out0 = out@;
    while k < text.len()
        invariant at <= k <= text@.len(), out@ =~= out0 + text@.subrange(at as int, k as int),
        decreases text@.len() - k,
    {
        out.push(text[k]);
        k += 1;
    }
    Some(out)
}

/// What the exchange with the daemon has done so far.
pub struct Exchange {
    /// Daemon edits applied to the agent's copy of the daemon's text.
    pub seen: usize,
    /// The agent's edit (or, if none was needed, the close) has been sent.
    pub edit_sent: bool,
}

/// A daemon message, classified by the glue. `Error` is handled by the glue before `step`.
pub enum Msg {
    /// An `edit` notification for this file.
    DaemonEdit,
    /// The response to the barrier (cursor) request.
    Barrier,
    /// The response to the agent's edit.
    EditAck,
    /// The response to the close.
    CloseAck,
    Other,
}

pub enum Act {
    /// Apply the daemon's edit to the agent's copy of the daemon's text.
    Apply,
    /// Compute the agent's edit against that copy and send it with revision `seen`.
    SendEdit,
    SendClose,
    Done,
    Ignore,
    /// More daemon edits than `usize` counts; give up.
    Overflow,
}

/// The exchange's state machine. Safety: the agent's edit is computed at most once, only
/// after the barrier, from the daemon's text plus exactly the `seen` daemon edits it was sent
/// before the barrier, and carries revision `seen`; no daemon edit is applied after it.
pub fn step(s: &Exchange, m: &Msg) -> (r: (Exchange, Act))
    ensures
        r.1 is Apply ==> !s.edit_sent && r.0.seen == s.seen + 1 && !r.0.edit_sent,
        !(r.1 is Apply) ==> r.0.seen == s.seen,
        r.1 is SendEdit ==> !s.edit_sent && r.0.edit_sent,
        s.edit_sent ==> r.0.edit_sent,
        r.0.edit_sent && !s.edit_sent ==> r.1 is SendEdit,
        r.1 is Done ==> s.edit_sent,
        (m is DaemonEdit && !s.edit_sent && s.seen < usize::MAX) ==> r.1 is Apply,
        (m is Barrier && !s.edit_sent) ==> r.1 is SendEdit,
{
    let same = Exchange { seen: s.seen, edit_sent: s.edit_sent };
    match m {
        Msg::DaemonEdit => {
            if s.edit_sent {
                (same, Act::Ignore)
            } else if s.seen == usize::MAX {
                (same, Act::Overflow)
            } else {
                (Exchange { seen: s.seen + 1, edit_sent: false }, Act::Apply)
            }
        },
        Msg::Barrier => {
            if s.edit_sent {
                (same, Act::Ignore)
            } else {
                (Exchange { seen: s.seen, edit_sent: true }, Act::SendEdit)
            }
        },
        // Only sent after the edit, so only answered after it.
        Msg::EditAck => (same, Act::SendClose),
        Msg::CloseAck => {
            if s.edit_sent { (same, Act::Done) } else { (same, Act::Ignore) }
        },
        Msg::Other => (same, Act::Ignore),
    }
}

} // verus!
