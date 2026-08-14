# Exact prototype extraction check

Scope: user requested row-count and Aeneas extractability checks. No repair attempted.

Full IMDb: baseline and prototype each materialize 2,936,093 rows. Exact sorted four-ID output bags also match. See the archived `results/extraction/joblight/optimizedv2-prototype/rowcount.log`.

Charon passed (exit 0). Aeneas failed (exit 2) with `Unimplemented binary operation` at `crate/src/optimizedv2/q46.rs:18`, on `membership[row.0 as usize] = ordinal + 1`. Lean generation/typechecking did not complete. Pins match the existing known-good anchor; see ../preflight.json.

Attempt history: one Charon run, one Aeneas run, exact prototype preserved byte-for-byte; no source changes, opacity, generated-code edits or pin changes applied. All reachable functions are required coverage.

The existing project's M002 indexed-mutation/checked-add temporary is a possible precedent; it has not been applied here. This report answers the requested check and does not claim that a repaired variant extracts.

## Resolution

Resolved by independently assessed, user-directed P001/P002 prototype repairs. Final Charon, Aeneas and Lean statuses are all zero. Generated module contains no new axioms, opaque declarations or sorry. Full IMDb exact output bag remains 2,936,093 matching rows. See ../result.json; the original check result is preserved in ../result-original.json.
