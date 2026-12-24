// NEGATIVE: openat without O_NOFOLLOW may land wherever a symlink points.
// Fd-relative sandbox model (authored by agents).
//
// Models `open_base_and_relative` + `check_pinned` + `open_parent_beneath` in
// crates/teamtype/src/sandbox.rs on inodes, not names: an adversary may change the whole
// filesystem before every syscall. Proves: a successful open returns a directory inode reached
// from the pinned base inode, one real directory per checked name, each step valid in the
// filesystem as it was at that step. Without the pin check the start inode is unconstrained
// (negative/no_pin.rs).
//
// Trusted: openat(O_DIRECTORY|O_NOFOLLOW) on an fd returns the child inode the entry names at
// that moment, and only if it is a directory (not a symlink); fstat returns the fd's inode;
// the daemon pins the base before handling messages (pin_base_dir in daemon.rs).
use vstd::prelude::*;

verus! {

pub type Ino = nat;
pub type Name = int;

pub enum Kind { Dir, File, Symlink }

pub struct Fs {
    pub kind: Map<Ino, Kind>,
    pub entry: Map<(Ino, Name), Ino>,
}

pub open spec fn ints(v: Seq<i64>) -> Seq<Name> { v.map_values(|n: i64| n as int) }

// One `open_dir_nofollow` step in state `fs`.
pub open spec fn step_ok(fs: Fs, d: Ino, n: Name, c: Ino) -> bool {
    fs.entry.contains_key((d, n)) && fs.entry[(d, n)] == c
        && fs.kind.contains_key(c) && fs.kind[c] == Kind::Dir
}

// `chain[0]` is the base; chain[j+1] is reached from chain[j] by names[j] in states[j].
pub open spec fn reached(states: Seq<Fs>, names: Seq<Name>, chain: Seq<Ino>) -> bool {
    &&& chain.len() == names.len() + 1
    &&& states.len() == names.len()
    &&& forall|j: int| 0 <= j < names.len() ==> step_ok(states[j], chain[j], names[j], chain[j + 1])
}

// Trusted syscall: openat(dir, name, O_DIRECTORY|O_NOFOLLOW) in the current (adversarial) state.
#[verifier::external_body]
pub fn open_dir_nofollow(Ghost(fs): Ghost<Fs>, d: u64, n: i64) -> (r: Option<u64>)
    ensures
        r matches Some(c) ==> fs.entry.contains_key((d as nat, n as int))
            && (fs.entry[(d as nat, n as int)] == c as nat
                || fs.kind[fs.entry[(d as nat, n as int)]] == Kind::Symlink),
{
    unimplemented!()
}

// Trusted syscall: openat(CWD, canonical_base_dir, O_DIRECTORY) follows symlinks, so the
// adversary decides which directory it opens. No postcondition beyond being some inode.
#[verifier::external_body]
pub fn open_base_by_path() -> (r: Option<u64>) {
    unimplemented!()
}

// Mirrors open_base_and_relative (the opening part) + check_pinned.
pub fn open_base(pinned: u64) -> (r: Option<u64>)
    ensures r matches Some(b) ==> b == pinned,
{
    let b = open_base_by_path();
    match b {
        None => None,
        Some(b) => {
            // check_pinned: fstat(dir) must equal the pinned (dev, ino).
            if b != pinned { None } else { Some(b) }
        }
    }
}

// Mirrors open_parent_beneath's loop over the parent components.
// `states[j]` is the filesystem the j-th openat sees: chosen by the adversary.
pub fn open_parent_beneath(pinned: u64, names: &Vec<i64>, Ghost(states): Ghost<Seq<Fs>>)
    -> (r: Option<u64>)
    requires states.len() == names.len(),
    ensures
        r matches Some(d) ==> exists|chain: Seq<Ino>|
            #[trigger] reached(states, ints(names@), chain)
            && chain[0] == pinned as nat && chain.last() == d as nat,
{
    let ghost ns = ints(names@);
    let b = open_base(pinned);
    let mut dir = match b { None => { return None; } Some(b) => b };
    let ghost mut chain: Seq<Ino> = seq![dir as nat];
    let mut i: usize = 0;
    while i < names.len()
        invariant
            0 <= i <= names.len(),
            states.len() == names.len(),
            ns == ints(names@),
            chain.len() == i + 1,
            chain[0] == pinned as nat,
            chain.last() == dir as nat,
            forall|j: int| 0 <= j < i ==> step_ok(states[j], chain[j], ns[j], chain[j + 1]),
        decreases names.len() - i,
    {
        let c = open_dir_nofollow(Ghost(states[i as int]), dir, names[i]);
        match c {
            None => { return None; }
            Some(c) => {
                proof {
                    let old_chain = chain;
                    chain = chain.push(c as nat);
                    assert forall|j: int| 0 <= j < i + 1
                        implies step_ok(states[j], chain[j], ns[j], chain[j + 1]) by {
                        if j < i { assert(chain[j] == old_chain[j]); assert(chain[j + 1] == old_chain[j + 1]); }
                    }
                }
                dir = c;
            }
        }
        i += 1;
    }
    proof { assert(reached(states, ns, chain)); }
    Some(dir)
}

// No race: if every step sees one state `fs`, the result is the inode the checked path names
// from the pinned base in `fs` (the fd chain changes nothing in the single-actor case).
pub open spec fn lookup(fs: Fs, d: Ino, names: Seq<Name>) -> Option<Ino>
    decreases names.len()
{
    if names.len() == 0 { Some(d) } else {
        let n = names[0];
        if fs.entry.contains_key((d, n)) && fs.kind.contains_key(fs.entry[(d, n)])
            && fs.kind[fs.entry[(d, n)]] == Kind::Dir {
            lookup(fs, fs.entry[(d, n)], names.subrange(1, names.len() as int))
        } else { None }
    }
}

proof fn lemma_no_race(fs: Fs, states: Seq<Fs>, names: Seq<Name>, chain: Seq<Ino>)
    requires
        reached(states, names, chain),
        forall|j: int| 0 <= j < states.len() ==> #[trigger] states[j] == fs,
    ensures lookup(fs, chain[0], names) == Some(chain.last()),
    decreases names.len()
{
    if names.len() > 0 {
        let s2 = states.subrange(1, states.len() as int);
        let n2 = names.subrange(1, names.len() as int);
        let c2 = chain.subrange(1, chain.len() as int);
        assert(step_ok(states[0], chain[0], names[0], chain[1]));
        assert forall|j: int| 0 <= j < n2.len()
            implies step_ok(s2[j], c2[j], n2[j], c2[j + 1]) by {
            assert(step_ok(states[j + 1], chain[j + 1], names[j + 1], chain[j + 2]));
        }
        assert forall|j: int| 0 <= j < s2.len() implies #[trigger] s2[j] == fs by {
            assert(states[j + 1] == fs);
        }
        lemma_no_race(fs, s2, n2, c2);
    }
}

fn main() {}

} // verus!
