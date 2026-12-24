# In-place verification: editor sessions (`conn_core.rs`)
(authored by agents unless marked 🧑)

`crates/teamtype/src/conn_core.rs` is compiled by cargo and verified by `verification/inplace/check_conn.sh` (15 verified, 0 errors; 5 mutants rejected).

## Model
- `Sessions<S>`: one editor's map file (path bytes) -> server `S`
    - `EditorConnection::ot_servers` is a `Sessions<OTServer>` (was `HashMap<RelativePath, OTServer>`)
    - ghost `log()`: every open (`true`) and drop (`false`) of this editor, in order
    - `wf`: keys distinct; `dom()` contains f iff `is_open(log, f)` (last event for f is an open)
- ops (all verified)
    - `open`: log + (true, f); dom + f
        - `message_from_editor` Open
    - `drop_file`: log + (false, f); dom - f; returns the server iff it was there
        - Close, `invalidate_file`, rejected Edit
    - `contains`, `find` (private), `same` (byte equality)
- `held_by_any(eds, f)`: true iff some editor's `dom` has f
    - `DocumentActor::owns` = `!held_by_any(all editors' sessions, f)`, so `release_files` drops exactly the listed files no editor holds
- `N`-editor lemmas over `Seq<ISet>` (one set per editor)
    - `lemma_drop_one`: after one editor drops f or disconnects, f is held iff another editor holds it
    - `lemma_invalidate_all`: dropping f in every editor leaves nobody holding f

## Trusted glue
- `RelativePath::as_bytes`: equal bytes iff equal paths (`checked` admits one spelling per file)
- `Sessions::get` / `get_mut` (plain Rust): borrow the value; cannot change keys
- daemon `editor_connections: HashMap`: removing one editor leaves the others (std)
    - the composition with `lemma_drop_one` is by argument, not by Verus
- `invalidate_editor_file` loop, `release_files` writing each listed file

## Mutants (`check_conn.sh`)
- open logged as drop; `find` skips last key; drop keeps key; first editor ignored; first byte ignored
