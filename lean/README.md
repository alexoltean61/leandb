# Lean verification

The directories under `VerifiedBespoke/Joblight/` mirror the Rust implementations
in `src/joblight/impl/`. The generated [Optimized index](VerifiedBespoke/Joblight/Optimized.lean)
imports the active `optimized` extractions.

Each query has its own folder. For example, `Joblight/HashJoin/Q1/` contains
`Generated.lean` from Aeneas, the handwritten theorem in `Correctness.lean`,
and supporting proof modules in `Auxs/`. Shared relational semantics live in
`VerifiedBespoke/Relational/`.

| Rust implementation | Lean directory | Handwritten proof entry point |
| --- | --- | --- |
| [`nested-loop`](../src/joblight/impl/nested-loop/) | [`Joblight/NestedLoop/`](VerifiedBespoke/Joblight/NestedLoop/) | [Q1](VerifiedBespoke/Joblight/NestedLoop/Q1/FullRow/Correctness.lean) |
| [`hash-join`](../src/joblight/impl/hash-join/) | [`Joblight/HashJoin/`](VerifiedBespoke/Joblight/HashJoin/) | [Q1](VerifiedBespoke/Joblight/HashJoin/Q1/FullRow/Correctness.lean) |
| [`sort-merge`](../src/joblight/impl/sort-merge/) | [`Joblight/SortMerge/`](VerifiedBespoke/Joblight/SortMerge/) | [Q1](VerifiedBespoke/Joblight/SortMerge/Q1/FullRow/Correctness.lean) |
| [`optimized`](../src/joblight/impl/optimized/) | [`Joblight/Optimized/`](VerifiedBespoke/Joblight/Optimized/) | [Q24](VerifiedBespoke/Joblight/Optimized/Q24/CompactRow/Correctness.lean) |

The [historical Q24 compact proof-run summary](VerifiedBespoke/Joblight/Optimized/Q24/CompactRow/HistoricalProofRunSummary.json)
records token usage, estimated cost, elapsed time, and the axiom audit for the
earlier extraction.

From `lean/`, build the proof entry points with

```sh
lake build VerifiedBespoke.Joblight.NestedLoop.Q1.FullRow.Correctness \
  VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Correctness \
  VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Correctness \
  VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Correctness
```

## Run a proof attempt from tmux

From the repository root, run

```sh
python3 scripts/proof/prove-joblight.py --query 1 --implementation hash-join
```

The launcher prompts for an API key without echoing it. It also accepts an
existing `CODEX_API_KEY` or `OPENAI_API_KEY` environment variable. It uses
`gpt-6.2-sol` at medium reasoning effort. The launcher runs Codex inside a fresh
Linux bubblewrap filesystem. The agent can read the target extraction, contract
and its dependencies, the Lean toolchain and packages, `AGENTS.md`, and the
worked example in `VerifiedBespoke/Basic.lean`. It can edit a fresh
`Correctness.lean` and `Auxs/` and use private scratch and Lake build directories.
Legacy `Auxs/Spec.lean` inputs are read-only. The NestedLoop Q1 contract also
imports the generated NestedLoop Q2–Q9 modules. Codex filters the API key
variables from shell commands and restricts their network access.

The launcher rebuilds the candidate with a fresh Lake cache and audits the
solution. Each successful run installs the proof, its helpers and summary in
the query directory, including with `--no-publish`. The run keeps the new files
in `candidate/` and archives the prior proof and summary in `previous/`.
The launcher removes obsolete Lean helpers and preserves trusted inputs such
as legacy `Auxs/Spec.lean` files. Use
`--check-only` to verify an existing solution without a model call.

Add `--lean-mcp` to give the proof agent Lean goals, diagnostics, hover
information, and local declaration search. This uses the installed
`lean-lsp-mcp` executable on `PATH` and runs it under the same proof sandbox.
The server is off by default. Use `--no-lean-mcp` to turn it off explicitly.

Before starting Codex, the launcher reruns Charon and Aeneas into the run
directory and compares the resulting Lean byte for byte with `Generated.lean`.
It stops on a mismatch and records the diff. It also checks the extracted
entry point's axiom dependencies. For hash-join Q2, the launcher
loads [the checked-in contract](VerifiedBespoke/Joblight/HashJoin/Q2/FullRow/Contract.lean)
and [its FOL specification](VerifiedBespoke/Joblight/HashJoin/Q2/FullRow/Spec.lean)
automatically:

```sh
python3 scripts/proof/prove-joblight.py --query 2 --implementation hash-join
```

Every query has a `FullRow/` or `CompactRow/` layout folder for generated Lean,
specifications, contracts, and proofs. The proof launcher defaults to
`CompactRow` when it discovers a Rust function named `qN_compact` or a compact
adapter declared in Cargo metadata.

```sh
python3 scripts/extraction/extract-joblight.py optimized --queries 24,30,46 --input-layout CompactRow
python3 scripts/proof/prove-joblight.py --implementation optimized --query 24 --input-layout CompactRow --prepare-only
```

The compact Q24 and Q30 contracts use their SQL queries over the projected
columns and bound the output vectors by the number of answers with SQL bag
multiplicity.

For targets without a contract, the launcher generates `Spec.lean` and
`Contract.lean` in the layout folder from
`src/joblight/joblight_no_agg.sql` and the concrete types in `Generated.lean`.
The generator handles the JOB-light catalog's
projected columns, aliased tables, equality joins, and conjunctive integer
comparisons. Generated full-row contracts bound output by the product of the
participating input lengths. Generated compact contracts count matching rows
with SQL bag multiplicities.

Use `--prepare-only` to install a missing extraction and generate and check
the spec and contract without starting Codex. Run it before a proof attempt
when the extraction is missing. For a target that needs a different spec or hypothesis,
provide reviewed `Spec.lean` and `Contract.lean` files in the layout folder.
The contract names the `CorrectnessSolution` with a
`-- Proof solution: <qualified name>` line. For a solution named
`MyQuery.q_solution`, the contract defines `MyQuery.ProofContract.ExpectedSolution`
and `MyQuery.ProofContract.expectedHyp`. The proof imports the contract, uses
these definitions as its type and `hyp` field, and supplies its proof in
`refines`. The launcher checks the solution's type and hypothesis using Lean's
definitional equality.
Use `--protect <file>` for additional trusted definitions and `--check-only`
to validate an existing proof without starting Codex.

After a successful proof run, the launcher commits the verified query proof,
its imported helpers in `Auxs/`, and any generated specification or contract
changes, together with `ProofRunSummary.json`. It pushes that commit to the
branch's configured upstream when the branch was aligned before committing.
If the push fails, the commit stays local.
Use `--no-publish` to keep the proof and summary in the working tree or
`--publish-only` to publish an existing proof and its matching summary without a
model call. `--check-only` leaves Git and the published summary alone.

The launcher tests Codex's filesystem permissions before starting a paid run.
Run the same test independently with `--check-sandbox`. It checks command
network restrictions, writable outputs, read-only inputs, and isolation from
other proofs, Git history and prior builds. A failed check stops before any model call and records the
diagnostic in `sandbox-check.log`.

Each proof invocation writes a `summary.json`, Lean build log, and axiom report under
`results/proof-runs/<implementation>/q<n>/<Layout>/`. Git ignores `results/`.
New run folders use their UTC
start time, for example `run-20261206T142305.123456Z`. Sort these folder names
in reverse alphabetical order to see the newest first. Codex runs also save JSONL
events. The summary records Charon and Aeneas wall times in `extraction_seconds`,
input and output tokens, elapsed wall time through validation, and an estimated
USD cost using Standard short-context rates.
The run's `scratch/lean-timings.jsonl` records wall-clock time and exit status
for Lake and Lean commands run through the launcher's or agent's `PATH`.
The summary reports `lean_timing.total_seconds` and separate launcher and
agent totals for builds, Lean checks, and other Lake commands. Nested Lean
calls within a Lake command are counted once. Concurrent command durations
are summed, and Lean language-server requests are outside these command timings.

The estimate uses reported token usage, including cached tokens when present.
Separate tool charges, unreported cache writes, and long-context pricing can
affect the billed amount. [GPT-6.2 Sol rates](https://developers.openai.com/api/docs/models/gpt-6.2-sol)
