# Q30 dense planner extraction repair

## 1. Proposed change

Use indexed loops and keep the two early-exit title checks in small helpers.
The same source is compiled for the benchmark and extracted for Lean.

```diff
--- a/src/joblight/impl/optimized/v4/q30.rs
+++ b/src/joblight/impl/optimized/v4/q30.rs
@@ -31,57 +31,88 @@
     companies: Vec<i32>,
 }

+fn dense_size(titles: &Vec<(i32, i32)>) -> Option<usize> {
+    let mut largest = 0;
+    for i in 0..titles.len() {
+        let key = titles[i].0;
+        if key < 0 || key >= DENSE_KEY_LIMIT {
+            return None;
+        }
+        if key > largest {
+            largest = key;
+        }
+    }
+    let size = largest as usize + 1;
+    Some(size)
+}
+
+fn mark_titles(titles: &Vec<(i32, i32)>, positions: &mut Vec<u32>) -> bool {
+    for i in 0..titles.len() {
+        let key = titles[i].0 as usize;
+        if positions[key] != 0 {
+            return false;
+        }
+        positions[key] = 1;
+    }
+    true
+}
+
 impl DenseTitleIndex {
     /// Use one directly indexed company range per movie when eligible titles
     /// have unique, bounded nonnegative keys. Otherwise use the general plan.
-    fn new(titles: &[(i32, i32)], companies: &[(i32, i32)]) -> Option<Self> {
+    fn new(titles: &Vec<(i32, i32)>, companies: &Vec<(i32, i32)>) -> Option<Self> {
         if companies.len() >= u32::MAX as usize {
             return None;
         }
-        let mut largest = 0;
-        for &(key, _) in titles {
-            if !(0..DENSE_KEY_LIMIT).contains(&key) {
-                return None;
-            }
-            largest = largest.max(key);
-        }
-
-        let mut positions = vec![0u32; largest as usize + 1];
-        for &(key, _) in titles {
-            let position = &mut positions[key as usize];
-            if *position != 0 {
-                return None;
-            }
-            *position = 1;
-        }
-        for &(key, _) in companies {
-            if let Some(position) = positions.get_mut(key as usize) {
-                if *position != 0 {
-                    *position += 1;
+        let Some(size) = dense_size(titles) else {
+            return None;
+        };
+        let mut positions = Vec::with_capacity(size);
+        for _ in 0..size {
+            positions.push(0);
+        }
+        if !mark_titles(titles, &mut positions) {
+            return None;
+        }
+        for i in 0..companies.len() {
+            let key = companies[i].0 as usize;
+            if key < positions.len() {
+                let position = positions[key];
+                if position != 0 {
+                    let next = position + 1;
+                    positions[key] = next;
                 }
             }
         }

-        // For an eligible key, the count is biased by one. Reuse the buffer
-        // for the biased scatter cursor, with zero reserved for empty groups.
+        // Reuse the biased counts as scatter cursors. Zero denotes an empty group.
         let mut end = 0;
         let mut ranges = Vec::with_capacity(positions.len());
-        for position in &mut positions {
+        for key in 0..positions.len() {
             let start = end;
-            if *position > 1 {
-                end += *position - 1;
-                *position = start + 1;
+            let count = positions[key];
+            if count > 1 {
+                end += count - 1;
+                let cursor = start + 1;
+                positions[key] = cursor;
             } else {
-                *position = 0;
+                positions[key] = 0;
             }
             ranges.push(CompanyRange { start, end });
         }
-        let mut payloads = vec![0; end as usize];
-        for &(key, id) in companies {
-            if let Some(position) = positions.get_mut(key as usize) {
-                if *position != 0 {
-                    payloads[(*position - 1) as usize] = id;
-                    *position += 1;
+        let mut payloads = Vec::with_capacity(end as usize);
+        for _ in 0..end as usize {
+            payloads.push(0);
+        }
+        for i in 0..companies.len() {
+            let (movie, id) = companies[i];
+            let key = movie as usize;
+            if key < positions.len() {
+                let position = positions[key];
+                if position != 0 {
+                    payloads[(position - 1) as usize] = id;
+                    let next = position + 1;
+                    positions[key] = next;
                 }
             }
         }
@@ -91,11 +122,17 @@
         })
     }

-    fn execute(&self, cast_infos: &[(i32, i32)]) -> Vec<RowTCiMc> {
+    fn execute(&self, cast_infos: &Vec<(i32, i32)>) -> Vec<RowTCiMc> {
         let mut output = Vec::new();
-        for &(movie_id, cast_id) in cast_infos {
-            if let Some(range) = self.ranges.get(movie_id as usize) {
-                for &company_id in &self.companies[range.start as usize..range.end as usize] {
+        for i in 0..cast_infos.len() {
+            let (movie_id, cast_id) = cast_infos[i];
+            let key = movie_id as usize;
+            if key < self.ranges.len() {
+                let range = &self.ranges[key];
+                let start = range.start as usize;
+                let end = range.end as usize;
+                for position in start..end {
+                    let company_id = self.companies[position];
                     output.push(RowTCiMc {
                         t_id: movie_id,
                         ci_id: cast_id,
@@ -214,12 +251,12 @@
         let companies = vec![(1, 10), (2, 20), (4, 40), (-1, 30), (1, 11), (1, 10)];
         let index = DenseTitleIndex::new(&titles, &companies).unwrap();
         let rows: Vec<_> = index
-            .execute(&[(5, 1), (4, 2), (-1, 3), (1, 4), (2, 5), (9, 6)])
+            .execute(&vec![(5, 1), (4, 2), (-1, 3), (1, 4), (2, 5), (9, 6)])
             .into_iter()
             .map(|row| (row.t_id, row.ci_id, row.mc_id))
             .collect();
         assert_eq!(rows, [(4, 2, 40), (1, 4, 10), (1, 4, 11), (1, 4, 10)]);
-        assert!(DenseTitleIndex::new(&[(1, 1), (1, 1)], &companies).is_none());
+        assert!(DenseTitleIndex::new(&vec![(1, 1), (1, 1)], &companies).is_none());
     }

     #[test]
```

## 2. Equivalence obligation

Preserve dense-plan selection, company grouping, and the ordered result vector
on supported targets with at least 32-bit `usize` and sufficient allocation
resources. Timing, allocator callback traces, allocation failure, and panic
source locations are outside the observation scope.

## 3. Independent assessment

Both versions apply the same company-length, key-range, and duplicate-title
checks in input order. Indexed company and cast lookups use the same key
conversion and length test as the original vector operations. With company
count `N < u32::MAX`, biased group counts are at most `N + 1` and cumulative
offsets are at most `N`. For a group occupying `[start, end)`, its final
cursor is `end + 1`. Scatter and emission visit identical payloads in order.

Indexed emission relies on the private constructor to establish valid ranges.
This holds for both production callers of the fast path and need not hold for
a fabricated private index. Filling a vector through a reserved capacity can
have a different allocator trace from allocating it already filled.

## 4. Scope

The compact benchmark preserves title filtering, fallback selection, output
order, and duplicates. The full-row entry point and shared fallback are outside
the change.

## 5. Evidence

The original pinned extraction rejected an outer loop break. Both alternative
MIR modes rejected nested-loop returns. The proposed source builds with pinned
Charon and Aeneas. The candidate Lean module, compact SQL specification, and
contract typecheck. The entry point depends on `propext`, `Classical.choice`,
and `Quot.sound`.

## 6. Coverage

The extracted entry point retains both dense and fallback paths, including
their reachable bodies.

## 7. User decision

The user accepted the tested Q30 refactor with “I mean, it's fine.”

equivalence-ratified: user-accept-q30-compact-indexed-loops
