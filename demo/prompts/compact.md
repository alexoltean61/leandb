Return the complete `candidate.rs` file. Keep
`pub fn query(db: &crate::Db) -> Vec<crate::OutputRow>`. The following types
are already defined in the crate root.

```rust
{schema}
```

Read columns by field name. `None` represents SQL NULL. A comparison or
equality join involving NULL does not match. Prefer matching on `Option`
directly. Construct `OutputRow` values with the projected IDs.
