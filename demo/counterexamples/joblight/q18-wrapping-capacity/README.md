# JOB-light Q18 wrapping capacity

`candidate.rs` is the Rust revision from the January 1, 2027 demo proof run at
21:22 UTC. It used release mode with integer overflow checks enabled.
`Counterexample.lean` contains the verified refutation. `inputs/` contains the
matching extraction, SQL specification, proof contract, and loader column order.

The witness has `Usize.max / 2 + 1` copies of `(0, 0, 8200)` in `movie_keyword`
and empty `title` and `cast_info` tables. Every keyword row passes the initial
filter. The contract admits repeated IDs and the expected answer is empty.

The sizing loop exits when `capacity / 2 >= keywords.len()`. Even the largest
`usize` falls short after division by two. The loop doubles with `wrapping_mul`,
so the capacity eventually reaches zero and stays there. Lean proves that
`DemoQuery.run` diverges. The witness fits the contract's element-count bound
and exceeds the byte limit of a native Rust vector.

To check the saved proof, run these commands from the root of a temporary copy
of the repository with Lean dependencies installed.

```bash
archive=demo/counterexamples/joblight/q18-wrapping-capacity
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
