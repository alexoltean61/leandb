// JOB-light queries without aggregates. All implementations share schema types.
pub mod schema;

#[path = "nested-loop/mod.rs"]
pub mod nested_loop;
#[path = "sort-merge/mod.rs"]
pub mod sort_merge;

#[path = "hash-join/mod.rs"]
pub mod hash_join;

pub mod optimized;

// Preserve the original nested-loop query paths for existing callers.
pub use nested_loop::*;
