# JOB-light Q18 bucket overflow

`candidate.rs` is the exact Rust revision. `Counterexample.lean` proves that
`DemoQuery.run` diverges on a database admitted by the fixed contract. `inputs/`
contains the matching extraction, SQL specification, proof contract, and loader
column order. The archived revision uses the earlier integer-column layout.

The witness has `Usize.max / 2 + 1` copies of one keyword row with
`keyword_id = 8200`, plus empty title and cast tables. The contract admits repeated
IDs and the SQL result is empty. The hash-table sizing loop doubles its size
until the size wraps to zero. Every subsequent iteration keeps that size at zero.

To check the saved proof, run the following from the root of a temporary copy of
the repository with Lean dependencies installed.

```bash
archive=demo/counterexamples/joblight/q18-bucket-overflow
target=lean/VerifiedBespoke/Joblight/Demo/Q18/FullRow
mkdir -p "$target"
cp demo/lean/GenericRows.lean lean/VerifiedBespoke/
cp "$archive"/inputs/*.lean "$target/"
cp "$archive/Counterexample.lean" "$target/Correctness.lean"
cp "$archive/inputs/joblight-columns.json" joblight-columns.json
python3 scripts/proof/prove-joblight.py --implementation demo --query 18 --input-layout FullRow --check-only
```

The launcher verifies `JoblightDemoQ18.q18_no_solution_with_expected_hyp`,
records `counterexample_verified: true` in the run summary, and exits with
status `1` to report that the refinement claim fails.
