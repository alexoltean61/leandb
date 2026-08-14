# JOB-light chaining hash joins

`joblight::hash_join::q1::q1(&db)` implements the non-aggregate JOB-light Q1:
`SELECT mc.id, t.id, mi_idx.id`, with company type 2 and info type 112.
`query::<INFO_TYPE, COMPANY_TYPE>` retains the existing parameterized interface.

The folder exposes Q1–Q70 with the same const-generic templates and result
row types as nested-loop and sort-merge. All return rows without aggregation.
Q1 retains its original, separately verified implementation.

For Q2–Q70 the physical plan is:

1. Filter/project each relation to `(movie_id, row_id)` pairs.
2. Order relation indices by post-filter cardinality. Build chaining multimaps
   for all but the largest relation; scan the largest as the probe. If any input
   is empty, no tables are built.
3. For each consecutive run of equal probe keys, test build relations from
   smallest to largest and compare complete keys within their bucket chains. Reject the run as soon as a build
   side has no match. Allocate the group array only after the smallest build
   input matches.
4. Gather each build side's matching IDs once for that run, then expand the
   Cartesian product of complete matches using query-specific, inline output functions. Output
   columns remain in the original SQL order. No partial join result is materialized.

Consecutive probe rows with the same key share hash lookups and match collection.
Separated runs of the same key are processed independently, so unsorted inputs
retain every match. Only the at-most-five relation indices are sorted; input rows
are never sorted.
Q1 similarly builds its two smallest filtered relations, with its own planner
and probe functions. Every version preserves duplicate rows and join-key
multiplicities, including duplicate title IDs. None assumes primary keys.
Result order can change with the chosen plan. There is no `COUNT(*)` or deduplication.

`table.rs` stores bucket heads in `Vec<Option<usize>>` and nodes in `Vec<Entry>`.
Each entry holds a signed key, projected ID, and next index. Prepending a node
links only to older nodes, giving a decreasing-index termination measure for
chain scans. Buckets number the build input's row count, with a minimum of one.
The hash is `(key as u32 as usize) % bucket_count`, covering negative keys and
`i32::MIN` without signed absolute-value overflow. Full-key comparisons reject
collisions. This deterministic modulo hash can have long chains on adversarial
or patterned keys; no constant-time worst-case lookup is claimed.

All projections are materialized to obtain exact filtered cardinalities.
Auxiliary memory is proportional to the input projections and build tables,
plus the current matching group and the final output. Building is linear in the
build rows. Probe work includes bucket-chain scans and matching combinations;
collisions and unsuccessful partial joins can cause quadratic work even when
the final result is small. With duplicates, output can be as large as the product
of all participating input sizes. Building smaller inputs minimizes table rows,
not necessarily every workload's runtime.

```sh
cargo test --test joblight_q1_hash_join
make joblight hash-join             # all 70
make hash-join QUERIES=2,26,61       # selected entry points
# Equivalent: QUERIES=1 bash scripts/extraction/extract-joblight.sh src/joblight/impl/hash-join
(cd lean && LEAN_NUM_THREADS=4 nice -n 19 lake build VerifiedBespoke.Joblight.HashJoin)
```

The extraction target defaults to all 70 queries. `QUERIES` selects a subset.
Generated definitions are in `lean/VerifiedBespoke/Joblight/HashJoin/Q<N>/FullRow/Generated.lean`,
namespace `joblight_hash_join_q<N>`; LLBC is in `src/joblight/llbc/hash-join/`.
Progress and Charon/Aeneas/Lean logs are in
`results/extraction/joblight/hash-join/`.
All reachable query, planner, build, probe, scan, and output helper bodies are
extracted concretely. Generated query definitions use separate per-query namespaces.
No generated Lean is manually edited, and no helpers are made opaque.

Only Q1 has a FOL correctness theorem. The remaining queries have execution and
extraction checks, with no new correctness proofs.
The handwritten theorem `JoblightHashJoinQ1.q1_spec` separately proves that the
extracted query terminates and its set abstraction equals the existing FOL query:
`↟res = q1_fol.output ↟db`. It covers all three physical plans under
`movie_companies.length * titles.length * movie_info_idxs.length ≤ Usize.max`.
No primary-key, sorted-input, or collision-freedom assumption is needed. Order and
multiplicity are abstracted away in the FOL conclusion. The final theorem uses
only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

```sh
make verify-joblight-hash-join-q1
```

This target re-extracts Q1 and builds `lean/VerifiedBespoke/Joblight/HashJoin/Q1/FullRow/Correctness.lean`.
The proof has no dependency on the sort-merge proof work in progress.
