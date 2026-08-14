# APPROVED — next_group loop extraction

## 1. Minimized before/after diff

Status: APPROVED by the user; Category B; independent assessment in sections 2–6.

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

## 2. Obligation

**fork === upstream.** For the same inputs and initial cursors, the factored
implementation must return the same ordered `Some(groups)` or `None` and leave
exactly the same cursor vector, including early exits. All 70 query results must
therefore preserve order and duplicate multiplicities.

Sections 2–6 summarize the findings of the distinct, read-only
`fvs-equivalence-assessor` agent `/root/assess_merge_fix`. The assessor inspected
the final proposal and did not apply the change or grant ratification.

## 3. Drafted equivalence argument

The independent assessor found that the exhaustion helper visits the same input
indices in the same order, performs the same equality checks, and mutates nothing.
The alignment helper retains the same short-circuit conditions and individual
cursor increments. On exhaustion, both implementations stop at the same input:
earlier cursors retain their advances and later cursors remain untouched. Returning
through a helper does not roll back mutation through `&mut positions`.

Key selection is unchanged. The returned alignment Boolean selects the same retry
or run-construction path with identical cursors. Run construction is unchanged, so
half-open ranges, ordered groups, and cursor advancement past duplicate runs are
identical. `Vec::is_empty()` and `len() == 0` have the same Boolean value. Signed
key extremes need no arithmetic assumption; sortedness is needed for join meaning
but not for this step-by-step equivalence argument. Key/row uniqueness is unnecessary.

Validated nonempty calls require one valid cursor per input, each at most its input
length; all query callers create one zero cursor per input and preserve that bound.
Ordinary safe Rust reference rules and sufficient execution resources apply. Helpers
add no heap allocation. Malformed cursors still reach the same ordered checks and
retain preceding mutation before a bounds panic, but **panic source locations and
stack frames can change**. A panic hook branching on source location with an invalid
cursor is a falsifier of unrestricted observational equivalence; that observer is
outside the validated internal-call contract. The helper is private.

Supporting evidence: the orchestrator ran the saved differential harness over
12,000 generated inputs, arities 0–5, zero/nonzero/end cursors, duplicate and extreme
keys: 25,997 calls had identical return values and post-call cursors, including
`None` calls. The assessor inspected but did not independently run the harness.
This evidence supports the argument; it is not a machine-checked proof.

## 4. Blast radius

All 41 sort-merge query-template modules directly call this private shared helper;
all 70 concrete sort-merge entry points and their generic APIs observe its groups,
termination, and cursor-dependent iterations. Unchanged Cartesian-product loops
preserve their exact result rows, order, and multiplicities when the group sequence
is preserved. No error variant or exhaustion reason is merged. Existing nested-loop
source and call graphs are unchanged. Generated Lean gains concrete helper
functions; full regeneration and downstream checks remain required.

## 5. Alternatives considered

- Opaque/excluded kernel or helpers would surrender required alignment coverage.
- An external model of `Vec::is_empty` would not fix the loop-prepass blocker;
  `len() == 0` avoids adding that external dependency.
- No demonstrated annotation/config-only repair was supplied.
- A cfg-gated alternative could preserve the original production body but would
  require extraction === production equivalence and two maintained bodies.
- A toolchain repair could retain the original source; no verified compatible fix
  for the pinned revisions was supplied.

The chosen obligation follows from an ungated production-source rewrite.

## 6. Coverage rationale

All 70 sort-merge entry points and the shared kernel/helpers are required concrete
coverage. Their bodies are needed for monotone cursor movement, exhaustion and
partial state on `None`, retries, complete duplicate runs, and downstream products.
The assessor recommends this rewrite for human review under the stated validated
caller contract. Scoped extraction and differential tests do not replace full
extraction, Lean checking, or human ratification.

## 7. Human disposition

Approved by the user on 2026-12-02 in response to the explicit request to apply
this refactor and rerun full extraction. User response: “Do”.

equivalence-ratified: user-2026-12-02-apply-outer-continue

This records the user's approval; the orchestrator and assessor do not independently
issue ratification. Approved scope: exact proposed diff plus extraction and checks.
