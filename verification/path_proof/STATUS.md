# path-proof STATUS

Files (this dir): `path_proof.rs` (proof), `negative/*.rs` (11 negative controls), `check.sh` (runs all), `probe/` (differential test against the real url 2.5.8).
Run: `./check.sh`. Result: `path_proof.rs` 28 verified, 0 errors; every negative control reports errors (1 to 2).
Repo checkout was not touched; nothing committed (no repo change needed, see bug below).

## What is proved (Verus)
Paths are lists of components `c` (what `Path::components` yields: split on '/', drop empty and "." pieces, keep "..").
- `roundtrip_comps` / `thm_roundtrip`: for every absolute byte path p (any bytes, no NUL restriction needed) whose components contain no "..":
  - the URI path `ser(comps(p))` is inside the modelled parser domain (parse returns the same segments),
  - `to_file_path` output is absolute and `comps(back(uri)) == comps(p)`, i.e. the returned `AbsolutePath` equals the input (PathBuf equality is component-wise).
  - Byte-exact equality does NOT hold and is not claimed: `/a//b`, `/a/./b`, `/a/` normalize (std already normalizes them), and `/C:` returns `/C:/` (to_file_path appends '/' after a trailing drive-letter-looking segment, lib.rs:3103). Components are unchanged.
- `thm_injective`: if `to_file_uri(p1) == to_file_uri(p2)` then `comps(p1) == comps(p2)`. Holds for all paths including ones with "..".

## Modelled url code (copied logic, hand-translated to spec fns)
- encode set: `SPECIAL_PATH_SEGMENT` = CONTROLS(<0x20, >0x7e) + space " < > ` # ? { } / % backslash (parser.rs:20-42); per-component `percent_encode` (uppercase hex) from `path_to_file_url_segments` (lib.rs:2948, Unix).
- `percent_decode` and `file_url_segments_to_pathbuf` (lib.rs:3064): '/' + decode(segment) per segment, trailing-'/' drive-letter rule.
- parse of `file:///...` (parser.rs:512 file/file host, 1189 `parse_path`): modelled as identity on the pieces provided every piece (a) has no byte of the PATH set or backslash, (b) is not a dot segment (any of ".", "%2e", "..", "%2e%2E", ".%2e", ...; modelled as decode(piece) in {".", ".."}), (c) is nonempty. Outside this domain the model returns None and the theorem fails (this is how "..", '#', '?' etc. show up).

## Trusted base (not proved)
1. `Path::components` and `PathBuf ==` behave as `filt(pieces(.))` and component equality (std, Unix).
2. The url parser model above: "file://" prefix and empty host handling, `parse_path` being identity on clean, dot-free pieces (including that the first-segment Windows-drive-letter branches never fire: the leading empty segment pushes the path one slash deeper, parser.rs:1330 `segment_start == path_start + 1`), leading-slash trimming, no query/fragment since '?' '#' are encoded. Checked by reading parser.rs and by the differential test below, not by Verus.
3. `Url::to_string` returns the serialization unchanged; `from_file_path`/`to_file_path`/`expect`s do not fail (checked in the model for the result being absolute; Ok-ness of Url::parse is part of trust item 2).
4. No executable copy of the url functions is verified; only spec-level translations. Verus cannot run the `url` crate.
5. Unix only (the `cfg(windows)` paths are not modelled).

## Differential check against the real crate (probe/, url =2.5.8, not a proof)
Exhaustive over all absolute paths of up to 7 bytes after the root from alphabet `/ . : | C % # a ? \ <space> 0xC3` (39,089,245 paths): 0 mismatches between `Path` equality of input and `Url::from_file_path -> to_string -> Url::parse -> to_file_path`, for every path without a ".." component; no two such paths share a URI. This supports the trust items 1-2.

## Negative controls (all must fail; they do)
`negative/`: drop_hash, drop_percent, drop_question, drop_brace_open, drop_slash, drop_backslash, drop_space, drop_nonascii, drop_controls (each removes one byte class from the encode set), bad_hex (off-by-one hex digit), allow_dotdot (drops the no-".." precondition). Expect `verification results:: N verified, K errors` with K>=1.

## Bug found (real, small): ".." components do not round-trip
`AbsolutePath::try_from` accepts any absolute path; the URL parser resolves dot segments, so a ".." in the path is collapsed on re-parse.
Real-crate output (probe, url 2.5.8):
```
"/a/../b" -> file:///a/../b -> "/b"   path_eq=false
"/a/b/.." -> file:///a/b/.. -> "/a/"  path_eq=false
"/.."     -> file:///..    -> "/"     path_eq=false
```
Effect: `AbsolutePath("/a/../b").to_file_uri().to_absolute_path() == AbsolutePath("/b")`. The proof shows exactly this is the only loss: the `allow_dotdot` control fails at the model's "not a dot segment" requirement. Distinct URIs are still never shared (`/a/../b` and `/b` give different URI strings), so injectivity of `to_file_uri` is unaffected; the loss is in `to_absolute_path`.
Reachability: `agent_edit.rs:103` calls `AbsolutePath::try_from(path)?.to_file_uri()` on a caller path, and `RelativePath::try_from_absolute` rejects "..", but only after this conversion could have rewritten the path. URIs coming from editors already pass through `FileUri::try_from`, which normalizes via `Url::parse(..).to_string()`. I did not trace a concrete exploit. Minimal fix (not applied, repo untouched): reject (or lexically normalize) `ParentDir` components in `AbsolutePath::try_from`, or make `to_file_uri` return an error for them. Note `/a#b`-style cases (bug 2) are fine: '#', '?', '%', '\\', '{', '}', space, controls, non-ASCII all round-trip in the model and in the exhaustive test.

## Remains
- optional: executable Verus copies of the encoder/decoder loops tied to the spec (`enc`/`dec`).
- optional: model the dot-segment pop so the theorem covers ".." as "equals lexical normalization" instead of excluding it.
