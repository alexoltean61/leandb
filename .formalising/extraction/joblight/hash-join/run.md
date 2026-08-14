# JOB-light hash-join extraction

Target: `src/joblight/impl/hash-join` (folder in the root crate), Q1–Q70.
Coverage: every reachable query, planner, chaining-table, scan, probe, and output
helper must have a concrete Lean body. No helpers are opaque or excluded.
The extraction driver stops on failure and records the actual subprocess status.
See `results/extraction/joblight/hash-join/progress.json` for the selected
queries, fingerprint, phases, and results.

## Pinned tools

Auto-detected tools: `aeneas/charon/bin/charon`, `aeneas/bin/aeneas`.
Aeneas and project Lean backend: `7a7f1877748970de106198d786a12e5a247cf193`.
Charon HEAD and Aeneas charon-pin: `e68dadd56293b3675a1fd7d866cd829aaa02d48e`.
These match the known-good anchor in `src-modifications.json`. No pin drift.
Both clones are at their pins; remote branch staleness was not inferred.

## Implementation and extraction

Q1 and `table.rs` retain their previously verified source verbatim. Q2–Q70
are generated from the existing filter/projection templates. Separate concrete
scan and output-expansion functions keep Aeneas symbolic execution small;
the generated queries never call sort-merge code. All queries materialize their
non-aggregate row results, including duplicate multiplicities.

The first large-function prototype extracted for representative three-table
queries but translated slowly; its five-table attempt was intentionally stopped.
The code was factored during initial implementation, before the final extraction
pass. An intermediate pass was also intentionally stopped for the probe-run
optimization. Neither interruption was an unsupported-feature failure.
The optimized engine passed representative Q2/Q26/Q61 extraction checks before
starting the final all-query pass. No generated Lean was edited, and no new
extraction repairs, assumptions, or Category-B changes were introduced.
The root reversible repair records still describe the earlier sort-merge repair.

## Validation and proof scope

Rust checks compare all 70 complete result bags against nested loops on signed
extremes, duplicates, and 100 generated databases. Shared-engine checks cover
2–5 relations, all largest-input positions, empty relations, collisions, and
consecutive/nonconsecutive repeated probe keys. Existing Q1 tests also pass.
The 23 e2e fixture tests pass, including all 70 hash-join SQL count comparisons.

Full-IMDb Q1/Q2/Q5/Q20/Q26/Q35/Q56/Q70 results also match DuckDB. Reports and
single-run timing comparisons are archived under
`results/extraction/joblight/hash-join/`. Performance depends on the data and
output size; hash join was not faster on every sampled query.

No new correctness proofs were requested. The existing Q1 FOL theorem still
builds and uses only propext, Classical.choice, and Quot.sound. Q2–Q70 have
execution and extraction checks only. Backend Slice/StringIter sorry warnings
are inherited; no generated query or helper body introduces a sorry or axiom.
