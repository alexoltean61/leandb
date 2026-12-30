# Repository instructions

Indent with two spaces per level. Avoid tab characters.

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

## Isolated proof attempts

Use `scripts/proof/prove-joblight.py` for fresh attempts. The launcher checks
the stored `Generated.lean`, `Spec.lean`, and `Contract.lean` before starting
Codex and reports any missing inputs. Use `--check-sandbox` to
test isolation without a model call and `--check-only` to audit an existing proof.

Start with an empty `Correctness.lean` and fresh `Auxs/`. Keep any legacy
`Auxs/Spec.lean` read-only. Use `lean/VerifiedBespoke/Basic.lean` as the sole
worked example. Other JOB-light proofs, earlier attempts, Git history and
previous project build outputs are outside the sandbox. Use the run's scratch
directory for temporary checks. The launcher verifies candidates in a clean
build and installs each successful proof in the query directory. It archives
the previous proof in the run’s `previous/` directory.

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

Before starting a proof agent, build and audit the stored `Generated.lean`.
Run extraction separately when the Rust entry point changes or its generated
Lean is missing. Keep the stored extraction fixed during proof setup and runs.

- Inspect the generated Lean module for explicit `axiom` declarations, opaque stand-ins for Rust definitions, and uses of `sorry` or `admit`.
- In a temporary Lean file, import the generated module and run `#print axioms` on each extracted entry point. Run the file with `lake env lean` from the `lean/` directory.
- The allowed dependency set is `propext`, `Classical.choice`, and `Quot.sound`. Treat any other axiom dependency, including `sorryAx`, or any placeholder found in the generated source as a failed check. Fix the extraction or report the exact declaration and dependency.
- Keep installed extraction reports and logs under `results/extraction/joblight/`. Record the entry point and its axiom list in the JSON report alongside the audit log.

For example, the optimized compact Q46 audit file contains

```lean
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Generated
#print axioms joblight_optimized_compact_q46.optimized.compact.q46.q46_compact
```
