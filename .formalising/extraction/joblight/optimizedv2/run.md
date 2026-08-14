# Optimized v2 Q46 extraction and Rust benchmark

User-authorized optimization: intersect the three filtered inputs before copying
cast payloads. Final source: `src/joblight/impl/optimized/v2/q46.rs`. The initial
`optimized/prefilter.rs` experiment and its superseded extraction files were removed
when the user requested a separate `optimizedv2` folder with one query source file.

Pins match the known-good anchor and Lean dependency:

- Aeneas: `7a7f1877748970de106198d786a12e5a247cf193`
- Charon: `e68dadd56293b3675a1fd7d866cd829aaa02d48e`
- Both clones are at the documented revisions (0 commits ahead/behind).

`make optimizedv2` passes cache preflight, Charon, Aeneas and the generated Lean
definition build. Coverage is all reachable bodies, including dense/sparse key
lookup, all scans, seed selection, small-input intersection, cast prefilter,
cast-presence compaction, CSR grouping, and output materialization. Generated
Lean has no `sorry`, new `axiom`, or `opaque` declaration. No new extraction
repair, opacity, toolchain change, or source-equivalence workaround was needed.
The already recorded M002 checked-add temporary is reused in shared scatter.
Root extraction-repair records remain unchanged; this is a new algorithm,
explicitly requested by the user, rather than a repair claimed equivalent by
construction.

The extraction driver fingerprints shared optimized Rust sources for optimizedv2, so a
change in reused helpers invalidates its extraction cache. Fresh `make optimized`
also passes; the original `VerifiedBespoke.Joblight.Optimized.V1.Q46.FullRow.Correctness` proof and
the new `VerifiedBespoke.Joblight.Optimized.V2.Q46.FullRow.Generated` module build together. The original
proof does not cover v2. No new correctness theorem is claimed.

Rust tests compare exact output multisets against nested-loop Q46, including
duplicates, strict year boundaries, signed extremes, 300 randomized small
databases, empty/disjoint relations, alternate const parameters, dead cast rows,
and candidates without cast. The focused three-target suite has 8 passing tests.
The end-to-end runner suite checks SQL counts and report/CLI behavior, including
optimizedv2 and rejection of unsupported queries.

Release-mode Rust benchmark: three alternating full-IMDb trials per version,
2,936,093 output rows on every trial. Median optimized=1.577702193s,
optimizedv2=0.668467407s; speedup=2.3601781874x. Includes preparation, output
materialization and disposal; excludes CSV load and report writing. Raw
observations and reports are archived in `results/extraction/joblight/optimizedv2/benchmark/`. During these trials,
Serde spelled the report's implementation field `optimized-v2`, while CLI and paths
used `optimizedv2`. An explicit serialization rename now makes these consistent;
this report-only correction is outside the measured query and does not change
the Rust query implementation. Raw benchmark files are preserved as emitted.

The custom Q46 benchmark wrapper has been removed at the user's request.
The supported benchmark interface is the shared e2e runner:
`cargo run --release --manifest-path e2e/Cargo.toml -- --implementation optimizedv2 --queries 46`.
Direct alternating e2e trials are recorded separately from the historical
wrapper-driven trials above; their standard JSON reports are preserved without
changing the runner or query implementation.

Direct e2e rerun completed: 3 trials each, median optimized=1.576938162s, optimizedv2=0.697094986s, speedup=2.262x. All six standard reports return 2,936,093 rows and use the correct implementation labels. The summary and runner reports are archived under `results/extraction/joblight/optimizedv2/benchmark-e2e/`.
