# Checked-add cursor temporary: equivalence record

## 1. Change

```diff
--- a/src/joblight/impl/optimized/join.rs
+++ b/src/joblight/impl/optimized/join.rs
@@ -161,7 +161,8 @@
             let group = code - 1;
             let position = positions[group];
             values[position] = row.1;
-            positions[group] = position + 1;
+            let next_position = position + 1;
+            positions[group] = next_position;
         }
     }
     values
```

## 2. Obligation and observation scope

Ungated source rewrite: fork === upstream. Preserve values, mutations,
overflow behavior, bounds checks, and failure selection/order for the concrete
usize and Vec<usize> operations. Panic source coordinates and stack traces are
excluded as diagnostics, consistently with the earlier M001 extraction record.

## 3. Independent assessment

Assessor: /root/assess_optimized_temporary; distinct from the proposing bisector
/root/bisect_optimized_add. The assessor returned sections 2–6 before application.
Rust ordinary assignment evaluates RHS before the destination place. Both forms
therefore evaluate the same checked addition, then index positions, then store.
The temporary is a plain usize with no allocation, callback, or destructor.
No overflow/bounds check is removed and no wrapping arithmetic is introduced.
Overflow still precedes an invalid destination index, including when both fail.
The preceding payload write stays in the same order. No claim that a check is
unreachable is used. Compiler settings and execution resources are held fixed.

Panic hooks inspecting source coordinates could distinguish the added physical
line; that is explicitly outside the observation scope, not silently claimed
equivalent. No database primary-key or index-validity assumption is added.

## 4. Blast radius

Only scatter's cursor increment source shape changes. group_column, build_plan,
prepare, and Q46 observe the same values and duplicate multiplicities.
No signature, format, or data representation changes.

## 5. Alternatives and evidence

No opacity, unchecked indexing, disabled overflow checks, or pin change.
MWE oracles: original Charon0/Aeneas2; scalar0/0; temporary0/0.
The temporary variant emits Add(Panic), with generated checked addition before
Vec.index_mut. Config-only --mir elaborated/optimized experiments hit a different
nested-loop-return blocker and were not adopted. Full-source extraction and
Lean compilation must still pass after applying this change.

## 6. Coverage

The full Q46 query and every reachable optimized helper remain concrete required
coverage, including scatter. No generated Lean is manually edited.

## 7. User-directed application and testing

The user asked “let's see?” after the temporary-variable workaround was described
and after confirming the overflow check had not been removed. Application/testing
of this exact source shape proceeds under that existing user direction. This
records authorization to try the concrete rewrite, not a claim that the user
provided a formal semantic proof. The independent assessment is recorded above.

equivalence-ratified: user-try-checked-add-temporary-2026-12-03
