# 1. Proposed change

Proposer: /root/propose_prototype_add_fix. This original proposal makes no disposition or ratification; see ../../equivalence-gate/checked-add-membership.md for the subsequent independent review and human authorization.

```diff
-                if candidates[ordinal] != 0 { membership[row.0 as usize] = ordinal + 1; }
+                if candidates[ordinal] != 0 {
+                    let code = ordinal + 1;
+                    membership[row.0 as usize] = code;
+                }
```

Category B: requires a meaning judgment about Rust evaluation order and overflow/bounds failure order. All reachable functions remain concrete and required coverage. Standalone extraction clears this specific blocker only; full-source extraction and Lean compilation remain the success oracle.
