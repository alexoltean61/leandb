# Nested-return outer-continuation isolation

Result: PROPOSED Category B rewrite. Source has not been applied to the project. The independent equivalence gate must dispose of it.

## Reproduction

The standalone MFE is `minimal-boolean.rs` (11 lines). Charon succeeds, then Aeneas reports `Continue to outer loops are not supported yet` at `PrePasses.ml:656` and ignores the target body. No source-level labeled continuation or vector code is needed. The reconstructed LLBC excerpt is under `minimal-boolean/`. Full logs and generated output are archived under `results/extraction/joblight-q1/mwe/outer-continue/`.

Pinned local tools: Aeneas `7a7f1877748970de106198d786a12e5a247cf193`, Charon and Aeneas charon-pin `e68dadd56293b3675a1fd7d866cd829aaa02d48e`.

Every extraction run used `oracle.sh`, `set -o pipefail`, and captured `${PIPESTATUS[0]}` immediately after the actual Charon/Aeneas pipeline. Commands use low priority. No Lean build was needed for the Aeneas-layer isolation.

To rerun from this repository root, use the oracle below. Its local counter and
outputs are under `results/extraction/joblight-q1/mwe/outer-continue/`.

```sh
bash .formalising/extraction/joblight-q1/mwe/outer-continue/oracle.sh minimal-boolean
```

The original search stopped at 11 of its 12 runs. An archived counter preserves
that state. A fresh checkout starts with an empty counter.

## Shrink then grow

The baseline copied just the original `next_group` into a standalone Rust library. Removing key selection retained the exact failure (`shrink3`). More aggressive deletion exposed the adjacent nested-return restriction instead (`shrink`, `shrink2`, `shrink4`, `shrink5`, `minimal`). A scalar-only core with a pre-loop false return restored the original diagnostic (`shrink6`). Growing the smallest nested-scan core by adding only the aligned boolean and distinct post-scan true return produced the final self-contained 11-line MFE (`minimal-boolean`). This is the smallest reproduction found within the bounded search; no claim of exhaustive global minimality is made.

## Successful source proposal

`candidate.rs` is a standalone candidate for `next_group`; `proposed-merge.rs` contains the complete merge source, retaining sort_by_movie_id. `proposed-merge.diff` is the exact source diff. Gate section 1 is in `../../equivalence-gate/outer-continue-section-1.md`.

The candidate extracts both early-return scans into private helpers without changing their check/mutation order. It also uses `inputs.len() == 0` because `inputs.is_empty()` otherwise produced an unknown external axiom at these pins. This control-flow rewrite is Category B: equality of returned ranges, panic behavior and cursor mutations is a semantic question.

Candidate run 5: Charon exit 0, Aeneas exit 0; the archived `candidate/lean/Repro.lean` contains concrete `def` bodies for `next_group`, `inputs_exhausted`, `align_to_key`, and their loops. There are no `axiom`, `opaque`, `sorry`, or ignored target bodies in that file. Remaining warnings concern missing range Step overflow fields in builtin trait metadata. This successful scoped extraction is not a full-project Lean build claim.

## Differential evidence

`differential.rs`, built with `rustc --edition 2024 -O`, compares exact returned ranges and complete post-call cursor vectors after every call through exhaustion. It passed 318,916 cases: 278,916 exhaustive cases over sorted key bags of length up to 3 with keys -1/0/1 and every valid starting cursor for arities 0 through 3, plus 40,000 deterministic random cases with duplicate keys and varying valid cursors for arities 4 and 5. This evidence supports review; it does not replace the independent assessment or human disposition.

## Oracle history

| Run | Variant | Charon | Aeneas | Observation |
|---|---|---|---|---|
| 1 | `baseline.rs` | 0 | 1 | Continue to outer loops are not supported yet |
| 2 | `candidate-initial.rs` | 0 | 0 | extracts; unknown external Vec::is_empty |
| 3 | `shrink.rs` | 0 | 1 | Returns inside of nested loops are not supported yet |
| 4 | `shrink2.rs` | 0 | 1 | Returns inside of nested loops are not supported yet |
| 5 | `candidate.rs` | 0 | 0 | extracts; no unknown external definitions or axioms |
| 6 | `shrink3.rs` | 0 | 1 | Continue to outer loops are not supported yet |
| 7 | `shrink4.rs` | 0 | 1 | Returns inside of nested loops are not supported yet |
| 8 | `shrink5.rs` | 0 | 1 | Returns inside of nested loops are not supported yet |
| 9 | `shrink6.rs` | 0 | 1 | Continue to outer loops are not supported yet |
| 10 | `minimal.rs` | 0 | 1 | Returns inside of nested loops are not supported yet |
| 11 | `minimal-boolean.rs` | 0 | 1 | Continue to outer loops are not supported yet |
