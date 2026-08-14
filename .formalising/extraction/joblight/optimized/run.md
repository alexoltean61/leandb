# Optimized Q46 extraction

Pins match: Aeneas 7a7f1877748970de106198d786a12e5a247cf193,
Charon e68dadd56293b3675a1fd7d866cd829aaa02d48e. Coverage includes Q46 and every
reachable optimized helper, including direct lookup, sparse fallback, semijoin
reduction, prefix sums, scatter and output loops. No opacity or generated edits.

The initial full extraction failed on one residual AddChecked in scatter.
The three-run MFE isolated indexed assignment across an IndexMut block boundary.
M002 uses an independently assessed fresh temporary, preserving checked
addition, bounds checks and evaluation/failure order. See equivalence-gate/ and
the root reversible records for the qualified diagnostic-observer scope.
Config-only MIR elaborated/optimized experiments hit another nested-loop-return
blocker and were not adopted. No toolchain pins were advanced.

`make optimized` succeeds through Charon, Aeneas, and Lean. The generated module
contains no sorry, axiom, or opaque declarations. The increment remains
`next_position ← position + 1#usize` before the mutable vector index.

22 focused/regression Rust tests and all 26 e2e tests passed. The full-IMDb
alternating benchmark returns 2,936,093 rows on every baseline/optimized trial;
median 5.568605s versus 1.588710s, or 3.505× speedup. CSV loading is excluded.
This extraction/test record does not claim a new Lean correctness theorem.
