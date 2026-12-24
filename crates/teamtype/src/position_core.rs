// SPDX-FileCopyrightText: 2026 Steven Hé (Sīchàng) <stevensichanghe@gmail.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Pure core of `Position` <-> character offset conversion, over a line-start table.
//!
//! Written in the Verus subset: this very file compiles with plain `cargo` (the `verus!` macro
//! erases the specs) and is verified by `verus`; see `verification/inplace/README.md`.
//! A "line-start table" `starts` lists, in strictly increasing order, the character offset
//! where each line begins (`starts[0] == 0`); lines end at `\n` only (Ropey is built without
//! `cr_lines` and `unicode_lines`, see Cargo.toml). `total` is the content's length in chars.
//! The code is deliberately free of `anyhow`, `?` and `Rope`, which Verus cannot take; the thin
//! glue in `types.rs` builds the table and turns `None` into the error messages.
use vstd::prelude::*;

verus! {

/// The table describes some text of `total` chars.
pub open spec fn wf(starts: Seq<usize>, total: int) -> bool {
    &&& starts.len() >= 1
    &&& starts[0] == 0
    &&& forall|i: int, j: int| 0 <= i < j < starts.len() ==> #[trigger] starts[i] < #[trigger] starts[j]
    &&& starts[starts.len() - 1] <= total
}

/// Length of line `l` in chars, including its `\n` if it has one.
pub open spec fn line_len(starts: Seq<usize>, total: int, l: int) -> int {
    if l + 1 < starts.len() { starts[l + 1] - starts[l] } else { total - starts[l] }
}

/// Largest valid column of line `l`: a non-last line excludes its `\n`, so a column
/// cannot alias the next line's start.
pub open spec fn bound(starts: Seq<usize>, total: int, l: int) -> int {
    line_len(starts, total, l) - if l + 1 < starts.len() { 1int } else { 0int }
}

/// `l` is the line containing offset `off`.
pub open spec fn is_line(starts: Seq<usize>, off: int, l: int) -> bool {
    &&& 0 <= l < starts.len()
    &&& starts[l] <= off
    &&& (l + 1 == starts.len() || off < starts[l + 1])
}

pub open spec fn pos_ok(starts: Seq<usize>, total: int, l: int, c: int) -> bool {
    0 <= l < starts.len() && 0 <= c <= bound(starts, total, l)
}

/// The containing line is unique.
pub proof fn line_unique(starts: Seq<usize>, off: int, a: int, b: int)
    requires
        wf(starts, off),
        is_line(starts, off, a),
        is_line(starts, off, b),
    ensures a == b,
{
    if a < b {
        assert(starts[a + 1] <= starts[b]) by {
            if a + 1 < b { assert(starts[a + 1] < starts[b]); }
        }
    }
    if b < a {
        assert(starts[b + 1] <= starts[a]) by {
            if b + 1 < a { assert(starts[b + 1] < starts[a]); }
        }
    }
}

/// `Position::try_from_offset`: `None` iff `off > total`; otherwise the containing line and
/// the column within it. The column may equal the line length (an offset just after a `\n`
/// belongs to the next line, so this only happens on the last line).
pub fn from_offset(starts: &[usize], total: usize, off: usize) -> (r: Option<(usize, usize)>)
    requires wf(starts@, total as int),
    ensures
        off > total ==> r is None,
        off <= total ==> (r matches Some((l, c)) && is_line(starts@, off as int, l as int)
            && c == off - starts@[l as int]
            && c <= line_len(starts@, total as int, l as int)),
{
    if off > total {
        return None;
    }
    let mut l: usize = 0;
    while l + 1 < starts.len() && starts[l + 1] <= off
        invariant
            wf(starts@, total as int),
            starts.len() == starts@.len(),
            0 <= l < starts@.len(),
            starts@[l as int] <= off,
        decreases starts@.len() - l,
    {
        l += 1;
    }
    let c = off - starts[l];
    proof {
        if l + 1 < starts@.len() {
            assert(starts@[l as int] < starts@[l as int + 1]);
        }
    }
    Some((l, c))
}

/// `Position::try_to_offset`: `None` iff the line does not exist or the column is past the
/// line's end (excluding its `\n`); otherwise the offset.
pub fn to_offset(starts: &[usize], total: usize, line: usize, col: usize) -> (r: Option<usize>)
    requires wf(starts@, total as int),
    ensures
        pos_ok(starts@, total as int, line as int, col as int)
            ==> r == Some((starts@[line as int] + col) as usize),
        !pos_ok(starts@, total as int, line as int, col as int) ==> r is None,
        r matches Some(o) ==> o <= total,
{
    if line >= starts.len() {
        return None;
    }
    let is_last = line + 1 >= starts.len();
    let line_length = if is_last {
        total - starts[line]
    } else {
        // `wf` makes the line non-empty, so this cannot underflow: every non-last line
        // has its `\n`.
        starts[line + 1] - starts[line] - 1
    };
    if col > line_length {
        return None;
    }
    Some(starts[line] + col)
}

/// `G(F(o)) == o` for every `o <= total`.
pub proof fn offset_round_trip(starts: Seq<usize>, total: int, off: int, l: int)
    requires wf(starts, total), 0 <= off <= total, is_line(starts, off, l),
    ensures
        pos_ok(starts, total, l, off - starts[l]),
        starts[l] + (off - starts[l]) == off,
{
    if l + 1 < starts.len() {
        assert(starts[l] < starts[l + 1]);
    }
}

/// `F(G(l, c)) == (l, c)` for every accepted position, with no precondition (unlike the
/// pre-23c37e2 code that tested the last char of the line).
pub proof fn position_round_trip(starts: Seq<usize>, total: int, l: int, c: int)
    requires wf(starts, total), pos_ok(starts, total, l, c),
    ensures
        is_line(starts, starts[l] + c, l),
        0 <= starts[l] + c <= total,
{
    if l + 1 < starts.len() {
        assert(starts[l] < starts[l + 1]);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{from_offset, to_offset};

    #[test]
    fn small_table() {
        // "ab\n\ncd" -> lines "ab\n", "\n", "cd"
        let starts = [0, 3, 4];
        assert_eq!(from_offset(&starts, 6, 0), Some((0, 0)));
        assert_eq!(from_offset(&starts, 6, 3), Some((1, 0)));
        assert_eq!(from_offset(&starts, 6, 6), Some((2, 2)));
        assert_eq!(from_offset(&starts, 6, 7), None);
        assert_eq!(to_offset(&starts, 6, 0, 2), Some(2));
        assert_eq!(
            to_offset(&starts, 6, 0, 3),
            None,
            "column after the \\n aliases the next line"
        );
        assert_eq!(to_offset(&starts, 6, 2, 2), Some(6));
        assert_eq!(to_offset(&starts, 6, 3, 0), None);
    }
}
