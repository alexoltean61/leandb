# Extraction repairs

M001 — `src/joblight/impl/sort-merge/merge.rs`, Category B.

Factor the exhaustion scan and mutable alignment pass out of `next_group` and use
`len() == 0` instead of `Vec::is_empty`. This avoids Aeneas's unsupported reconstructed
outer-loop continuation and the unknown Vec builtin while retaining concrete bodies.
Independent assessment and user approval: `.formalising/extraction/joblight-q1/equivalence-gate/outer-continue.md`.
The user approved application with “Do” on 2026-12-02.

The reversible diff covers only this extraction repair, against the saved pre-repair
local source in `.formalising/extraction/joblight-q1/mwe/outer-continue/original-merge.rs`.
The new query implementations and directory reorganization predate the repair.
Aeneas: `7a7f1877748970de106198d786a12e5a247cf193`.
Charon: `e68dadd56293b3675a1fd7d866cd829aaa02d48e`. Project pins match.

M002 — `src/joblight/impl/optimized/join.rs`, Category B.

Bind the existing checked cursor increment to a fresh usize local before the
indexed assignment. This lets Charon reconstruct Add(Panic) instead of leaving
a cross-block AddChecked tuple. No overflow/bounds checks are removed.
Independent assessment and user-directed application/testing are recorded in
`.formalising/extraction/joblight/optimized/equivalence-gate/checked-add-cross-index-call.md`.
The reversible baseline is the local pre-repair optimized source snapshot.

M003 — `src/joblight/impl/optimized/v4/q24.rs`, Category B.

Bind the checked group-code addition to a scalar local before the indexed
assignment. The pinned extractor retains the same checked addition and vector
update. Independent assessment and user approval are recorded in
`.formalising/extraction/joblight/optimizedv4/compact/q24/equivalence-gate/checked-group-code.md`.
The reversible baseline is the pre-repair Q24 source snapshot in the same
extraction workspace.

M004 — `src/joblight/impl/optimized/v4/q30.rs`, Category B.

Use indexed loops in the dense Q30 planner and separate the title bounds
and uniqueness scans. Independent review and user acceptance are recorded in
`.formalising/extraction/joblight/optimizedv4/compact/q30/equivalence-gate/checked-dense-loops.md`.
The patch applies to the pre-repair Q30 source snapshot in that workspace.
