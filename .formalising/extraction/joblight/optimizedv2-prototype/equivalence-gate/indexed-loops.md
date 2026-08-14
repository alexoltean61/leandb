# Prototype iterator lowering

## 1. Proposed change

```diff
--- a/src/optimizedv2/q46.rs
+++ b/src/optimizedv2/q46.rs
@@ -11,9 +11,20 @@
     let mut rows = Vec::new();
     let mut present = filled(index.len(), 0);
     if index.is_dense() {
-        let largest = seed_rows.iter().map(|r| r.0).max().unwrap_or(0) as usize;
+        let mut largest = 0;
+        if seed_rows.len() > 0 {
+            largest = seed_rows[0].0;
+            for i in 1..seed_rows.len() {
+                let key = seed_rows[i].0;
+                if key > largest {
+                    largest = key;
+                }
+            }
+        }
+        let largest = largest as usize;
         let mut membership = filled(largest + 1, 0);
-        for row in seed_rows {
+        for i in 0..seed_rows.len() {
+            let row = &seed_rows[i];
             if let Some(ordinal) = index.lookup(row.0) {
                 if candidates[ordinal] != 0 {
                     let code = ordinal + 1;
@@ -21,7 +32,8 @@
                 }
             }
         }
-        for row in &db.cast_infos {
+        for i in 0..db.cast_infos.len() {
+            let row = &db.cast_infos[i];
             if row.movie_id >= 0 && (row.movie_id as usize) < membership.len() {
                 let code = membership[row.movie_id as usize];
                 if code != 0 {
@@ -31,7 +43,8 @@
             }
         }
     } else {
-        for row in &db.cast_infos {
+        for i in 0..db.cast_infos.len() {
+            let row = &db.cast_infos[i];
             if let Some(ordinal) = index.lookup(row.movie_id) {
                 if candidates[ordinal] != 0 {
                     rows.push((row.movie_id, row.id));
```

## 2. Obligation

Category B: fork === upstream against the P001 prototype. Preserve output rows/order/multiplicities, presence vector, mutations and failures for identical inputs and build settings.

## 3. Independent assessment

Assessor /root/assess_prototype_add_fix, distinct from proposer /root. Returned before application.

For empty seed_rows both versions select signed zero before the usize cast. Otherwise the first key initializes largest, and after each index largest is the maximum of the processed prefix. Singleton, all-negative, duplicate maxima and i32 extremes are preserved. Tied maxima are the same scalar. The final cast and checked largest+1 remain unchanged; negative maxima are not clamped.

Each borrowed-vector traversal and its indexed replacement visit the same shared references in increasing index order. Neither iterated vector is mutated during traversal. Duplicate seed writes, duplicate cast output rows, body operation order and presence marking remain identical. New first-element indexing is guarded by len>0; each loop index is less than the stable vector length, so these accesses introduce no new failure. Existing candidate/membership/presence bounds checks and checked addition retain order.

Assumptions: exact diff, defined Rust execution, identical architecture/compiler/overflow/panic settings. Source-location/backtrace/debugger observations and resource-sensitive timing are excluded. A panic hook branching on a moved source location falsifies stronger unrestricted equivalence. No key uniqueness, nonnegative-key, referential integrity or index-consistency assumption is required.

## 4. Blast radius

prepare, finish_groups, group_column, execute, query/q46 and JoinPlan metadata observers receive identical state or existing semantic failures. Source diagnostic observers have the explicit limitation above. Charon/Aeneas intentionally see a different representation.

## 5. Alternatives and evidence

Keeping iterator adapters retains four new axioms and missing Iterator map/max fields. Opacity/exclusion/external definitions would replace required behavior with trust. No working model/toolchain-only fix is established. A cfg-gated body is feasible but changes the obligation to extraction===production. The ungated choice is not technically mandatory; this packet assesses the actual proposed source diff.

The proposed exact source passed three existing prototype regression tests and full IMDb exact four-ID output-bag comparison, 2,936,093 rows. Full extraction and Lean typechecking remain pending at authorization time.

## 6. Coverage

All reachable helpers and dense/sparse branches remain required concrete coverage. Maximum computation, membership mapping, cast filtering, duplicates and presence marking remain within the implementation boundary. Acceptance requires disappearance of the four iterator axioms and successful Lean typechecking. No pin changes, opacity, unchecked operations or generated Lean edits are proposed.

## 7. User-directed application and testing

User's latest direction: “I mean, if it's extractable with aeneas, it's fine for me.” Applied as standing conditional authorization to finish the requested Aeneas source adaptation, preserving output semantics and concrete coverage. The exact loop diff received independent review above. This records permission to apply/test the repair, conditional on extraction success, not a user-supplied formal equivalence proof. No success is accepted unless the full generated module builds without new axioms.

equivalence-ratified: user-prototype-adaptation-conditional-extraction-2026-12-05
