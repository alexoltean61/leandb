# JOB-light sort-merge Q1: verified

`JoblightSortMergeQ1.q1_spec` in
`lean/VerifiedBespoke/Joblight/SortMerge/Q1/FullRow/Correctness.lean` is proved. Its original statement
is unchanged, and its original `sorry` has been removed.

The theorem proves termination and exact equality with the existing
`JoblightQ1.q1_fol.output` under the original conservative bound:

```text
movie_companies.length * titles.length * movie_info_idxs.length ≤ Usize.max
```

There is no primary-key, uniqueness, or presorted-input assumption. The output
abstraction uses the same set semantics as the existing nested-loop Q1 proof.
Sorting preserves duplicate multiplicities, and the output-loop proofs count
all emitted rows for the capacity argument.

## Proof dependencies

The handwritten modules below live under `lean/VerifiedBespoke/Joblight/SortMerge/Q1/`.

| Module | Result |
| --- | --- |
| `Auxs/Collect.lean` | Exact extracted filter/projection traversals |
| `Auxs/Runs.lean` | Sorted-run invariants and merge-pass properties |
| `Auxs/Sort.lean` | Extracted merge-sort termination, permutation preservation, sortedness |
| `Auxs/Bridge.lean` | Projected witnesses equal the existing FOL result |
| `Auxs/Scan.lean` | Exact contiguous cursor scans and stopping conditions |
| `Auxs/Groups.lean` | Exhaustion, maximum current key, and key alignment |
| `Auxs/GroupRuns.lean` | Complete nonempty equal-key runs and exact endpoints |
| `Auxs/Pending.lean` | Pending-witness preservation, partition, and progress |
| `Auxs/Next.lean` | Full extracted next-group termination and completeness |
| `Auxs/Enumerate.lean` | Full Cartesian output enumeration and exact output count |
| `Auxs/Witnesses.lean` | Arity-three bridges between index and FOL witnesses |
| `Auxs/Preprocess.lean` | Composition of actual query preprocessing with traversal |
| `Auxs/Traverse.lean` | Outer traversal correctness, capacity and termination |
| `Correctness.lean` | Unconditional composition under the original capacity bound |

The two composition helpers take explicit traversal/next-group contracts as
parameters. The final theorem discharges both with the proved implementations;
no such assumptions are added to `q1_spec`.

This proof work changes no Rust source, extracted implementation, or FOL
specification. Concurrent hash-join and other project work is independent and
was left untouched.

## Validation

Passed:

```sh
cd lean
LEAN_NUM_THREADS=4 nice -n 19 lake build \
  VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Correctness \
  VerifiedBespoke.Joblight.NestedLoop.Q1.FullRow.Correctness \
  VerifiedBespoke.Basic
```

The build completed successfully (1749 jobs). The final sort-merge theorem,
existing nested-loop `JoblightQ1.q1_spec`, and original
`Verif.q1_sat_spec` depend only on:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` dependency. All fourteen sort-merge proof modules pass the
FVS fallback style gate: at most 100 columns and two namespace dots per ordinary
identifier. Source checks find no `sorry`, `admit`, new `axiom`, or
`native_decide` in these modules.

## Practical notes for future extensions

- Use named, typed loop invariants and postconditions for manageable proof states.
- `step as` binder counts depend on continuation shape. A curried index-mut spec
  may expose `old, back, hold, hback` directly; a nested bind may instead retain
  `pair, hold, hback`. Inspect the goal before destructuring a result.
- Explicitly `change` a monadic expression to normalized tuple projections when
  tuple-pattern lets resist simplification. No extraction or transparency
  changes were needed.
- The output-capacity invariant charges emitted rows to consumed intervals of
  the first input, multiplied by the other two input lengths.
