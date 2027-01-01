# JOBlight Q24 bucket overflow

`q24-bucket-overflow.rs` is the exact Rust revision. `Counterexample.lean`
contains the witness database and the proof that the fixed contract admits it.
`q24-inputs/` contains the matching generated Lean, specification, and contract.

The witness has one title, one matching role-4 cast row, and `Usize.size / 2`
copies of the same matching company row. Doubling the company count wraps the
sparse bucket count to zero. A remainder by zero makes the query fail.

To reproduce the revision in the demo, select **JOBlight Q24** and drop the Rust
file into the **Verification** header. Check extraction, prepare the proof inputs, and
start the proof.

To check the saved proof without a model call, stage `q24-inputs/*.lean` in
`lean/VerifiedBespoke/Joblight/Optimized/Q24/CompactRow/` in a temporary copy of
the repo. Stage `Counterexample.lean` as `Correctness.lean` in the same directory.
Run the launcher from that copy's root.

```bash
python3 scripts/proof/prove-joblight.py --implementation optimized --query 24 --input-layout CompactRow --check-only
```

The run report records `counterexample_verified: true` and lists the Lean
axioms used by the refutation. The command exits with status `1` because the
refinement claim does not hold for this revision.

See [Q18 bucket overflow](q18-bucket-overflow/README.md) for the generic-row
counterexample and its replay instructions.
See [Q18 capacity shift](q18-capacity-shift/README.md) for the repaired Rust
revision whose sizing loop uses left shifts.
See [Q18 wrapping capacity](q18-wrapping-capacity/README.md) for the live demo
revision that doubles the bucket count with `wrapping_mul`.
