# Q24 checked group-code extraction repair

## 1. Proposed change

In `CompanyIndex::new` in `src/joblight/impl/optimized/v4/q24.rs`:

```diff
-                group_ids[group] = group + 1;
+                let code = group + 1;
+                group_ids[group] = code;
```

## 2. Equivalence obligation

Preserve both Rust entry points' result rows, multiplicities, and checked arithmetic and indexing behavior at the pinned toolchain. The observation scope excludes panic source coordinates, backtraces, and execution timing.

## 3. Independent assessment

The independent assessor checked that Rust basic assignment evaluates the right-hand side before the destination. Both forms perform the same primitive `usize` addition after the existing title count update, then index the same vector and write the same value. The fresh scalar local has no destructor or allocation. Checked builds preserve the failure order between overflow and an invalid index. This argument requires no assumption about the input keys or index validity. [Rust Reference](https://doc.rust-lang.org/reference/expressions/operator-expr.html#basic-assignments)

## 4. Scope

The shared company index is used by `q24_compact` and `q24`. Their inputs, return types, join logic, and output ordering are unchanged.

## 5. Evidence

The original source reaches Aeneas with a residual `AddChecked` at the indexed assignment. The isolated temporary variant succeeds with the pinned Charon and Aeneas. Its Lean translation performs the fallible addition before the mutable index operation. The original source with elaborated or optimized MIR reaches a nested-loop return error in the shared scatter helper.

## 6. Coverage

The target is the exact compact benchmark entry point and all reachable bodies. The proposed change keeps the checks and all these bodies in scope.

## 7. User decision

The user selected “Approve the one-line refactor” after reviewing the checked-add
rewrite and its evaluation order.

equivalence-ratified: user-approve-q24-checked-group-code
