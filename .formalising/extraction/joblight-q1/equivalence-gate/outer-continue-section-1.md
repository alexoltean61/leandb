# PROPOSED — next_group loop extraction

## 1. Minimized before/after diff

Status: PROPOSED; Category B; awaiting independent assessment and human disposition.

The next_group body is retained except for extracting its exhaustion scan and per-key alignment pass into private helpers and replacing Vec::is_empty with len() == 0 to use modeled Vec operations. The helpers retain the original loops, checks, cursor mutations, and early-return order. Their equality in observable behavior is a semantic claim requiring the equivalence gate.

Candidate full source: `.formalising/extraction/joblight-q1/mwe/outer-continue/proposed-merge.rs`.

```diff
--- a/src/joblight/impl/sort-merge/merge.rs
+++ b/src/joblight/impl/sort-merge/merge.rs
@@ -57,14 +57,12 @@
     inputs: &Vec<Vec<(i32, i32)>>,
     positions: &mut Vec<usize>,
 ) -> Option<Vec<(usize, usize)>> {
-    if inputs.is_empty() {
+    if inputs.len() == 0 {
         return None;
     }
     loop {
-        for r in 0..inputs.len() {
-            if positions[r] == inputs[r].len() {
-                return None;
-            }
+        if inputs_exhausted(inputs, positions) {
+            return None;
         }
         let mut key = inputs[0][positions[0]].0;
         for r in 1..inputs.len() {
@@ -72,18 +70,10 @@
                 key = inputs[r][positions[r]].0;
             }
         }
-        let mut aligned = true;
-        for r in 0..inputs.len() {
-            while positions[r] < inputs[r].len() && inputs[r][positions[r]].0 < key {
-                positions[r] += 1;
-            }
-            if positions[r] == inputs[r].len() {
-                return None;
-            }
-            if inputs[r][positions[r]].0 != key {
-                aligned = false;
-            }
-        }
+        let aligned = match align_to_key(inputs, positions, key) {
+            None => return None,
+            Some(aligned) => aligned,
+        };
         if aligned {
             let mut groups = Vec::new();
             for r in 0..inputs.len() {
@@ -97,3 +87,28 @@
         }
     }
 }
+
+fn inputs_exhausted(inputs: &Vec<Vec<(i32, i32)>>, positions: &Vec<usize>) -> bool {
+    for r in 0..inputs.len() {
+        if positions[r] == inputs[r].len() {
+            return true;
+        }
+    }
+    false
+}
+
+fn align_to_key(inputs: &Vec<Vec<(i32, i32)>>, positions: &mut Vec<usize>, key: i32) -> Option<bool> {
+    let mut aligned = true;
+    for r in 0..inputs.len() {
+        while positions[r] < inputs[r].len() && inputs[r][positions[r]].0 < key {
+            positions[r] += 1;
+        }
+        if positions[r] == inputs[r].len() {
+            return None;
+        }
+        if inputs[r][positions[r]].0 != key {
+            aligned = false;
+        }
+    }
+    Some(aligned)
+}
```

Scoped oracle: original `baseline.rs` fails in PrePasses.ml:656 with "Continue to outer loops are not supported yet"; `candidate.rs` passes Charon and Aeneas (exit 0) and emits `candidate/lean/Repro.lean`. Original project Rust has not been edited.

Only section 1 is supplied by the proposer. Independent assessment and human disposition are outside this proposal.
