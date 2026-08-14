# Optimized Q46 proof validation

The proof targets implementation checkpoint `2a0eb2a` on branch
`stoian-more-workloads`. The optimized Rust sources, generated Q46 Lean definitions,
and LLBC are unchanged from that checkpoint.

Validated commands:

```sh
make optimized
(cd lean && LEAN_NUM_THREADS=4 lake build VerifiedBespoke.Joblight.Optimized.V1.Q46.FullRow.Correctness VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Correctness)
(cd lean && lake env lean ../.formalising/proofs/joblight-optimized-q46/TrustAudit.lean)
git diff --check
```

All commands passed. The extraction driver confirmed its completed extraction
and Lean-check cache against source stamp
`b7ba25293695821c7baaa337f27b556d5549523db6f7b2a61a593c22976600fd`.
The joint proof build completed successfully (1755 jobs).

`trust-audit.log` records dependency audits for the concrete index constructor,
planner, exact emitter, exact answer count, and all final Q46 correctness
entry points. Every root uses only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorryAx` or project-specific axiom occurs in these dependencies.

The main theorem is `JoblightOptimizedQ46.q46_correct`. Its only hypotheses are
`Q46InputCapacity db` and `Q46AnswerCapacity db`: strict machine-size bounds
for the four input tables and an exact duplicate-counting answer-size bound.
Its conclusion is total correctness against the existing FOL set semantics.
Exact payload and output-list contracts are proved separately. See
`lean/VerifiedBespoke/Joblight/Optimized/V1/Q46/README.md` for the full scope.
