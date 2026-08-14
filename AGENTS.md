# Repository instructions

## JOB-light proof layout

Use one folder per query at
`lean/VerifiedBespoke/<Benchmark>/<Implementation>/Q<n>/<Layout>/`. Use
`FullRow` or `CompactRow` for the layout. Put the handwritten proof entry
point in `Correctness.lean` and supporting modules in `Auxs/`.
The extraction scripts write `Generated.lean` in the same query folder.
Use the unversioned `Joblight/Optimized/Q<n>/<Layout>/` path for active optimized
queries. Their Rust source lives under `src/joblight/impl/optimized/`, with entry
points in `compact/` and `full/` and shared query planners in `shared/`.
Charon's LLBC lives under `src/joblight/llbc/optimized/`.

## Proof inputs

Keep generated Lean, Rust implementations, shared relational semantics, and
existing FOL specifications, data abstractions, and proof contracts fixed during
a proof attempt. State the target refinement goal and its database hypotheses
before starting the proof. Put new trusted specifications and proof contracts
at the query root as `Spec.lean` and `Contract.lean`.

## JOB-light correctness solutions

The `-- Proof solution: <qualified name>` line in `Contract.lean` names the
solution the launcher checks. For a solution named `MyQuery.q_solution`, use
`MyQuery.ProofContract` as the contract namespace. Define `ExpectedSolution`
there as the `CorrectnessSolution` type for the extracted entry point and FOL
query, and put the database predicate in `expectedHyp`.

In `Correctness.lean`, import the query's `Contract.lean` and define the named
solution with type `ProofContract.ExpectedSolution`. Set
`hyp := ProofContract.expectedHyp` and supply the proof in `refines`. Work in
`Correctness.lean` and `Auxs/` during the proof attempt.

## Audit every Rust-to-Lean extraction

After extracting a Rust entry point with Charon and Aeneas, build the generated Lean module and check both its source and its axiom dependencies before reporting success.

Before starting a proof agent, rerun extraction in a separate output directory and compare the generated Lean with the stored `Generated.lean`. Stop on differences and preserve both files for review.

- Inspect the generated Lean module for explicit `axiom` declarations, opaque stand-ins for Rust definitions, and uses of `sorry` or `admit`.
- In a temporary Lean file, import the generated module and run `#print axioms` on each extracted entry point. Run the file with `lake env lean` from the `lean/` directory.
- The allowed dependency set is `propext`, `Classical.choice`, and `Quot.sound`. Treat any other axiom dependency, including `sorryAx`, or any placeholder found in the generated source as a failed check. Fix the extraction or report the exact declaration and dependency.
- Record the entry point and its axiom list alongside the extraction and build results.

For example, the optimized compact Q46 audit file contains

```lean
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Generated
#print axioms joblight_optimized_compact_q46.optimized.compact.q46.q46_compact
```
