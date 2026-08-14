# Extraction repair assumptions

M001 adds no opaque definitions, excluded targets, external axioms, or database
primary-key assumption. All shared helper bodies remain required extraction coverage.
The equivalence claim concerns valid internal calls: one cursor per input, each
between zero and its input length, with ordinary safe Rust references and sufficient
execution resources. Query callers initialize and maintain these bounds.
Sorting is required for join meaning; duplicate keys and duplicate rows are allowed.
Bounds-panic diagnostic locations/stack frames for malformed internal cursors can
change after helper factoring and are outside the equivalence claim.
Extraction and Lean compilation do not constitute a correctness proof for sort-merge.

M002 adds no input constraints, opaque bodies, excluded helpers, or axioms.
The two forms preserve concrete usize/Vec values, updates and panic selection
under identical compiler settings. Source-coordinate and stack-trace differences
used as diagnostics are excluded; no claim of equivalence for arbitrary panic
hooks observing those locations is made. Q46 extraction remains full coverage.

M003 preserves the concrete checked addition and destination bounds check for
Q24's group-code assignment. The equivalence scope excludes panic source
coordinates and backtraces. All compact Q24 helpers remain in extraction coverage.

M004 preserves Q30's dense fallback decision and ordered output on targets
with at least 32-bit `usize` and sufficient allocation resources. The scope
excludes allocator traces, allocation failure, timing, and panic source
metadata. Both planner paths and their reachable functions are extracted.
