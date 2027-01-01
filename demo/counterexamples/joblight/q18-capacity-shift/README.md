# JOB-light Q18 capacity shift

`candidate.rs` is the repaired Rust revision from the live demo. It was built
in release mode with integer overflow checks enabled. `inputs/` contains the
matching extraction, SQL specification, proof contract, and loader column order.

For a `usize` of width `w`, the witness has `2^(w - 2) + 1` copies of the
keyword row `(1, 1, 8200)` and empty title and cast tables. The SQL answer is
empty. The Rust query wants a capacity of `2^(w - 1) + 2`. The largest power
of two it can reach is `2^(w - 1)`. Shifting that value left produces zero,
and every subsequent shift leaves the capacity at zero. Lean proves that
`DemoQuery.run` diverges on this input.

The contract admits repeated primary keys and bounds vector lengths in
elements. The witness fits that model and exceeds the byte limit for a native
Rust vector.

To check the saved proof, run these commands from the root of a temporary copy
of the repository with Lean dependencies installed.

```bash
archive=demo/counterexamples/joblight/q18-capacity-shift
target=lean/VerifiedBespoke/Joblight/Demo/Q18/FullRow
mkdir -p "$target"
cp demo/lean/GenericRows.lean lean/VerifiedBespoke/
cp "$archive"/inputs/*.lean "$target/"
cp "$archive/Counterexample.lean" "$target/Correctness.lean"
cp "$archive/inputs/joblight-columns.json" joblight-columns.json
python3 scripts/proof/prove-joblight.py --implementation demo --query 18 --input-layout FullRow --check-only
```

The launcher verifies `JoblightDemoQ18.q18_no_solution_with_expected_hyp`,
records `counterexample_verified: true`, and exits with status `1` to report
that the refinement claim fails.
