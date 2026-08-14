# Formalisation evidence

Keep the evidence a reviewer needs to check an extraction or a source change.

- Keep the final axiom report for each installed extraction with a current
  `Generated.lean`.
- Keep the equivalence assessments and exact pre-change Rust snapshots
  referenced by `src-modifications.json`. Preserve the snapshot bytes so
  they match the recorded hashes.
- Keep reproducers that the tests import or that a retained assessment needs
  to reproduce its findings.

The extractor writes progress, candidate audits, timings, and tool logs under
`results/extraction/joblight/<implementation>/`. The final axiom list for an
installed extraction is also saved here under `extraction/joblight/`. An
explicit `--check-generated` run writes its own evidence to its output directory.

Put scratch runs, raw logs, benchmarks, intermediate reproducer variants,
and superseded prototypes under `results/`. Git ignores that directory.

Active Rust inputs and LLBC live under `src/joblight/`. Generated Lean, specs,
and correctness proofs live under `lean/`. Proof runs write their working
files and logs under `results/proof-runs/`.
