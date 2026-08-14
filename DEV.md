# Check the existing query proof

From the repository root:

```sh
make verify
```

This fetches the pinned Lean dependency cache and builds
`lean/VerifiedBespoke/Basic.lean`, checking `Verif.q1_sound`,
`Verif.q1_complete`, and `Verif.q1_sat_spec`. To rerun only the proof build once
the cache is available:

```sh
cd lean
LEAN_NUM_THREADS=4 nice -n 19 lake build VerifiedBespoke.Basic
```

The proof covers the original Q1 in `src/main.rs`, extracted into
`lean/VerifiedBespoke/VerifiedBespoke.lean`. It relates that implementation to
`q1_fol`, a handwritten logical specification, under the title primary-key
assumption. The abstraction uses sets, so output order and duplicate
multiplicities are outside this theorem's statement. `Basic.lean` also prints
the axioms of the final theorem.

`make lean` and `make joblight` run extraction; they do not prove query
correctness. `lean/VerifiedBespoke/Joblight/NestedLoop.lean` contains the separate
nested-loop JOB-light query extraction. Its Q1 proof is described below; the other 69 queries
do not yet have corresponding correctness proofs.
`PipelineSketch.lean` and `ModularDecomposition.lean` are exploratory work and
are not the entry point of `make verify`.

The command checks the committed Lean extraction; it does not regenerate it.
After changing `src/main.rs`, re-extract with the pinned tools before claiming
the proof covers the changed Rust source.

# Check JOB-light Q1

From the repository root:

```sh
make verify-joblight-q1
```

This refreshes the JOB-light extraction if needed and checks
`lean/VerifiedBespoke/Joblight/NestedLoop/Q1/FullRow/Correctness.lean`. It concerns the company/title/info-index
join in `src/joblight/impl/nested-loop/q1.rs`, which is different from the older Q1 above.
`Joblight/Spec/Queries.lean` defines `q1_fol` over the shared schema in
`Joblight/Spec/Schema.lean`, using the existing FOL `Query` notation.
`Joblight/NestedLoop/Q1/FullRow/Auxs/Spec.lean` gives the record abstractions and the
database abstraction for the extracted types. Shared variables express the joins, and constants express the filters.

`JoblightQ1.q1_spec` proves `↟res = q1_fol.output ↟db` directly, using the existing
FOL semantics. Its invariants on the three extracted loops establish soundness,
preservation of previously collected tuples, and completeness for processed input
witnesses. The reusable `Verif.forEach_spec` rule in `ForEach.lean` handles iterator
bounds, indexing, vector capacity, processed prefixes, and termination. Each Q1 loop
supplies its own FOL witness and soundness obligations for the extracted loop body.
`mem_q1_output_iff` characterizes FOL membership through concrete input
witnesses; it is proved from the existing FOL semantics, not an executable reference
query. There is no separate output-list evaluator or plan-refinement theorem.

The conclusion uses set semantics, as in `Basic.lean`; order and duplicate
multiplicities are abstracted away.

The correctness theorem requires
`movie_companies.length * titles.length * movie_info_idxs.length ≤ Usize.max`.
This conservative bound ensures the concrete output fits even with duplicate
matches; it can reject inputs whose filtered output would fit. No primary-key
assumption is needed. The final theorem prints its axioms.

This target checks nested-loop JOB-light Q1. The sort-merge Q1 proof has its own
entry point in [the Lean proof layout](lean/README.md).

# Check hash-join JOB-light Q1

```sh
make verify-joblight-hash-join-q1
```

This re-extracts `src/joblight/impl/hash-join/q1.rs` and checks
`JoblightHashJoinQ1.q1_spec` in `lean/VerifiedBespoke/Joblight/HashJoin/Q1/FullRow/Correctness.lean`:
the extracted query terminates and `↟res = q1_fol.output ↟db`.
It uses the existing FOL query and relational semantics. The separate extraction's
full-field record and database abstractions are in `Joblight/HashJoin/Q1/FullRow/Auxs/Spec.lean`.
No executable reference query or replacement logical specification is introduced.

The proof covers exact filter/projection loops, zero/nonzero bucket initialization,
full-domain signed-key hashing, insertion with collisions, finite-chain traversal,
the two-table probe, and all three cardinality-based planner choices. The planner
also has a theorem that the probe input is largest. Duplicate keys and duplicate
rows are allowed; there is no primary-key, sorted-input, or collision-freedom
assumption. The FOL conclusion uses sets, so order and multiplicity are abstracted
away, as in the nested-loop theorem.

The only database-size precondition is the same conservative output-capacity bound
as nested-loop Q1:
`movie_companies.length * titles.length * movie_info_idxs.length ≤ Usize.max`.
The build proofs require no additional input-size bound beyond extracted vectors'
existing invariants. The final theorem prints exactly `propext`, `Classical.choice`,
and `Quot.sound`; it has no `sorryAx` or custom axioms. Existing upstream backend
warnings about `sorry` are outside this theorem's dependencies.

Proof helpers are split between `Joblight/HashJoin/Q1/FullRow/Auxs/Collect.lean`,
`Joblight/HashJoin/Q1/FullRow/Auxs/Table.lean`, and `Joblight/HashJoin/Q1/FullRow/Auxs/Probe.lean`. They do not import
the sort-merge proof. To check only the handwritten proof after
extraction:

```sh
cd lean
LEAN_NUM_THREADS=4 nice -n 19 lake build VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Correctness
```

# Run workload extraction

From the repository root:

```sh
make joblight                         # all nested-loop queries, the default
make joblight nested-loop
make joblight sort-merge
make joblight sort-merge QUERIES=1,2   # selected concrete queries
make joblight hash-join               # all 70; build smaller filtered inputs
make joblight hash-join QUERIES=2,56   # selected concrete hash joins
```

The join targets extract concrete entry points sequentially in query-number order.
For each query, they run Charon, Aeneas, and a Lean definition build before advancing.
The terminal prints the query, phase, elapsed time every 15 seconds, and log path.
A failure stops at the offending query and preserves completed outputs. A rerun
skips successful, checked queries whose source/tool fingerprint still matches.
This transpiles and typechecks definitions; it does not prove sort-merge correctness.

| Approach | Per-query LLBC example | Per-query Lean example | Import index |
| --- | --- | --- | --- |
| nested-loop | `src/joblight/llbc/nested-loop/full-row/joblight-nested-loop-q1.llbc` | `lean/VerifiedBespoke/Joblight/NestedLoop/Q1/FullRow/Generated.lean` | `lean/VerifiedBespoke/Joblight/NestedLoop.lean` |
| sort-merge | `src/joblight/llbc/sort-merge/full-row/joblight-sort-merge-q1.llbc` | `lean/VerifiedBespoke/Joblight/SortMerge/Q1/FullRow/Generated.lean` | `lean/VerifiedBespoke/Joblight/SortMerge.lean` |
| hash-join | `src/joblight/llbc/hash-join/full-row/joblight-hash-join-q1.llbc` | `lean/VerifiedBespoke/Joblight/HashJoin/Q1/FullRow/Generated.lean` | `lean/VerifiedBespoke/Joblight/HashJoin.lean` |

Each import index includes successfully extracted and checked queries for the
current source fingerprint. After a partial run it is a partial index; consult
`selected_queries`, `completed_queries`, `total_queries`, `current_query`, and
`status` in `results/extraction/joblight/<approach>/progress.json` for coverage.
The same directory contains separate `q<N>-charon.log`, `q<N>-aeneas.log`, and
`q<N>-lean.log` files. Aeneas logs include per-function translation diagnostics.
Successful axiom audits are recorded under `.formalising/extraction/joblight/<approach>/`.
Each query retains concrete types and helper bodies in its own namespace, avoiding
conflicting schema definitions when the import index loads several queries.
Nested-loop Q1 retains the `joblight` namespace used by its existing proof; other
queries use `joblight_<approach>_q<N>` with underscores in place of hyphens.

The folder-based script uses the same pipeline:

```sh
bash scripts/extraction/extract-joblight.sh src/joblight/impl/nested-loop
QUERIES=1,2 bash scripts/extraction/extract-joblight.sh src/joblight/impl/sort-merge
```

No folder argument selects nested-loop. Absolute implementation paths also work.
The Python driver is `scripts/extraction/extract-joblight.py`; its `--queries` argument accepts
`all` or comma-separated numbers. Full-row Lean goes under `Q<n>/FullRow/`
and LLBC goes under `full-row/`. Pass `--input-layout CompactRow --queries 46`
to extract the explicit Q46 compact entry into `CompactRow/` and `compact-row/`.
Tool overrides work with Make:

```sh
make joblight sort-merge QUERIES=1 CHARON=/path/to/charon AENEAS=/path/to/aeneas
```

JOB-light Rust source separates implementations into `src/joblight/impl/nested-loop/`
and `src/joblight/impl/sort-merge/`, sharing `impl/schema.rs`. For example,
`joblight::nested_loop::q1::q1` and `joblight::sort_merge::q1::q1` have the same
parameters and result type. Original root paths such as `joblight::q1::q1` remain
nested-loop re-exports. Each family retains its const-generic template and concrete
Q1–Q70 wrappers in separate files for each implementation.

Optimized Q24, Q30, and Q46 live in `src/joblight/impl/optimized/`. The `compact/`
and `full/` subdirectories contain the entry points for each layout, and
`shared/` contains the query planners used by both. Use
`make optimized` to extract the compact entry points or
`python3 scripts/extraction/extract-joblight.py optimized --input-layout FullRow` for full rows.
Charon writes LLBC under `src/joblight/llbc/optimized/`.

Sort-merge filters and projects each participating table, sorts by movie ID, then
aligns equal-key runs through `sort-merge/merge.rs`. Query-specific loops emit the
Cartesian product within matching runs, preserving duplicate multiplicities without
assuming unique title IDs. Output order may differ from nested-loop. For fixed
arity, merging takes linear time in sorted input sizes plus output size. Sorting
takes O(sum(n log n)) time and O(sum(n)) auxiliary space, excluding the output.

The [hash joins](src/joblight/impl/hash-join/README.md) use index-linked separate
chaining. Each filters/projects before choosing all but the largest relation to
build. Q2–Q70 use a shared planner that probes the largest and checks build inputs
from smallest to largest. Consecutive equal-key probe rows share hash lookups and match collection.
Query-specific loops then expand the complete matching group. An empty input returns
an empty join without building tables. Q1 retains its separately verified code.
Duplicate multiplicities are preserved; result order can differ.
`make hash-join` and `make joblight hash-join` extract all 70 concrete entry points
and typecheck their definitions. Only Q1 has a correctness proof.

Q2–Q70 use separate scan and output helpers to keep the functions that Aeneas
translates small. The query implementations share the hash-join engine.

To check generated import indexes and the existing nested-loop Q1 proof:

```sh
cd lean
LEAN_NUM_THREADS=4 nice -n 19 lake build VerifiedBespoke.Joblight.NestedLoop VerifiedBespoke.Joblight.SortMerge VerifiedBespoke.Joblight.NestedLoop.Q1.FullRow.Correctness
```

The JOB-light SQL files are `src/joblight/joblight.sql` and
`src/joblight/joblight_no_agg.sql`.

# Setup

Use [the setup scripts](README.md#setup) for a fresh environment. Setup
initializes the pinned Aeneas submodule. If the submodule entry is absent,
setup stages it at the initial commit specified in `scripts/setup/common.sh`.
Setup then reads the submodule's `charon-pin` and the project's
`lean/lean-toolchain`. Lake loads the Lean backend from the same submodule.
The manual setup notes below are for reference.

## MacOS

### Other Deps

dune:

```
brew install opam
sudo apt-get install opam
opam init

opam switch create 5.3.0

opam install calendar core_unix domainslib easy_logging menhir \
  ocamlformat.0.27.0 ocamlgraph odoc ppx_deriving ppx_deriving_yojson \
  progress unionFind visitors yojson zarith

# Note: You should put `N` at `opam init`.
eval $(opam env)
```

```
git clone https://github.com/AeneasVerif/aeneas
cd aeneas
git checkout 7a7f1877748970de106198d786a12e5a247cf193
make setup-charon -j40
# Note: This builds Aeneas.
make
export PATH=$PWD/bin/:$PWD/charon/bin/:$PATH
```

## Ubuntu

```
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

====

https://github.com/AeneasVerif/aeneas

Alexandru Oltean
22:14
git clone https://github.com/AeneasVerif/aeneas
cd aeneas
make setup-charon

Alexandru Oltean
22:16
export PATH=charon/bin/:$PATH

Alexandru Oltean
22:18
export PATH=$PWD/charon/bin/:$PATH
Program synthesis

Alexandru Oltean
22:28
brew install opam

Alexandru Oltean
22:35
https://github.com/opencompl/
seL4

Alexandru Oltean
22:40
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh

Alexandru Oltean
22:42
source ~/.bashrc

Alexandru Oltean
22:46
imediat dupa clone:

git checkout 7a7f1877748970de106198d786a12e5a247cf193

Alexandru Oltean
22:50
opam switch create 5.3.0

opam install calendar core_unix domainslib easy_logging menhir \
  ocamlformat.0.27.0 ocamlgraph odoc ppx_deriving ppx_deriving_yojson \
  progress unionFind visitors yojson zarith

Alexandru Oltean
22:53
https://deepspec.org/main

Alexandru Oltean
22:56
opam install dune

Alexandru Oltean
22:59
export PATH=$PWD/bin/:$PWD/charon/bin/:$PATH

Alexandru Oltean
23:09
https://lean-lang.org/install/
VNC

====== below are MCP tools ====

Alexandru Oltean
23:12
https://github.com/Beneficial-AI-Foundation/formal-verification-skills

Alexandru Oltean
23:13
MCP server:

https://github.com/oOo0oOo/lean-lsp-mcp

Alexandru Oltean
23:17
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

Alexandru Oltean
23:21
curl --proto '=https' --tlsv1.2 -L https://nixos.org/nix/install | sh -s -- --daemon

Alexandru Oltean
23:31
⇧⌘P

Alexandru Oltean
23:43
codex mcp add lean-lsp-mcp

Alexandru Oltean
23:45
codex plugin marketplace add Beneficial-AI-Foundation/plugins
codex plugin add fvs@beneficial-ai-foundation
