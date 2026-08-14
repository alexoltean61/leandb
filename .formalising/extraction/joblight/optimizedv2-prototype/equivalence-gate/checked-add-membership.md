# Prototype membership checked-add temporary

## 1. Proposed change

Target: `crate/src/optimizedv2/q46.rs`, `scan_cast`.

```diff
-                if candidates[ordinal] != 0 { membership[row.0 as usize] = ordinal + 1; }
+                if candidates[ordinal] != 0 {
+                    let code = ordinal + 1;
+                    membership[row.0 as usize] = code;
+                }
```

## 2. Obligation

Category B, fork === upstream: preserve values, mutations, checked arithmetic, bounds checks, panic selection/order and external effects for the same Rust inputs and build settings. This compares the original and repaired prototype only; it is not a proof against SQL or the separately maintained baseline.

## 3. Independent assessment

Assessor: `/root/assess_prototype_add_fix`, distinct from proposer `/root/propose_prototype_add_fix`. Assessment returned before application.

Ordinary Rust assignment evaluates its right-hand value before its destination place. Both forms evaluate the unchanged lookup and candidate guard, the same primitive usize addition, then the same row-key cast and mutable vector indexing, then the store. A candidate bounds failure prevents addition; overflowing addition prevents destination indexing; a destination bounds failure prevents the store. No check is assumed unreachable.

The fresh inferred-usize local has no allocation, callback, user-defined operator or destructor. Architecture, compiler/overflow settings, panic strategy and standard library are held fixed; inputs are valid Rust values without undefined behavior. No database uniqueness, referential integrity, nonnegative-key or index-validity assumption is introduced.

Panic source coordinates, backtraces/debugger presentation and resource-sensitive timing are excluded as diagnostics. A panic hook branching on a moved source location is a falsifier for stronger unrestricted equivalence.

Assignment-order reference consulted by assessor: https://doc.rust-lang.org/reference/expressions/operator-expr.html#basic-assignments

## 4. Blast radius

`prepare`, `finish_groups`, grouping, query emission and callers observing JoinPlan receive identical values/state or the same semantic failure. Output values, multiplicities and ordering remain identical between prototype forms. Charon/Aeneas intentionally see a different expression shape. Diagnostic observers have the explicit limitation above.

## 5. Alternatives and evidence

Keeping the original leaves the observed Aeneas failure. No configuration-only or annotation-only fix has been demonstrated. Opacity/exclusion would remove required coverage. An extraction-only cfg body is possible but duplicates the source; no evidence establishes that an ungated rewrite is necessary. No upstream toolchain fix is claimed.

The existing M002 temporary is local precedent at another site, not ratification here. New failure-order tests cover valid writes, negative/large destination indices, overflow and simultaneous bounds/overflow failures. MWE extraction oracles and full-source extraction must still pass; no build success is claimed in this packet.

## 6. Coverage

Every reachable helper and both dense/sparse branches remain required concrete coverage. No opacity, excluded body, external axiom, pin change, disabled overflow check, unchecked indexing or manually edited generated Lean is proposed. Extraction does not establish query correctness.

## 7. Human authorization

The user replied to approval of this exact diff: “I mean, if it's extractable with aeneas, it's fine for me.” This authorizes application/testing, conditional on successful extraction. The full pipeline must pass before this change is accepted as complete.

equivalence-ratified: user-prototype-temporary-conditional-extraction-2026-12-05
