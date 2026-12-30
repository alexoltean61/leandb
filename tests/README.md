# Tests

Run these commands from the repository root, where `Cargo.toml` is located.

## Run all Rust tests

```sh
cargo test
```

## Run the end-to-end tests

```sh
python3 -m unittest discover -s tests/e2e
```

## Run only the Q1 integration tests

The test target is named after `q1.rs`:

```sh
cargo test --test q1
```

## Run one specific test

```sh
cargo test --test q1 cast_info_first_variants_match_original_including_order
```

or:

```sh
cargo test --test q1 title_first_variants_match_each_other_and_return_the_same_rows
```

## Show output from tests

Rust captures test output by default. To display output from `println!` calls,
add `-- --nocapture`:

```sh
cargo test --test q1 -- --nocapture
```

The Q1 tests are implemented in [`q1.rs`](q1.rs).

## JOB-light Q1 sort-merge counterpart

```sh
cargo test --lib --test joblight_q1_sort_merge
```

These tests compare `joblight::sort_merge::q1::q1` and its parameterized
`query` with `joblight::nested_loop::q1`, preserving
duplicate multiplicities. They cover unsorted inputs, duplicate keys and rows,
filters, empty and disjoint inputs, signed key extremes, and generated inputs.
The counterpart sorts projections and merges the three inputs on movie ID;
its output order can differ from the original. These are execution checks,
not Lean correctness proofs. `python3 tests/e2e/test_runner.py` additionally compares
both implementations across all 70 queries with SQL on a fixture.

## JOB-light Q1 chaining hash join

```sh
cargo test --test joblight_q1_hash_join
```

These checks compare bags against nested-loop Q1, including duplicate rows,
empty/filtered/disjoint inputs, signed key extremes, and 400 generated databases
under both predicate parameter sets. They also exercise each probe-side choice,
post-filter cardinalities, and forced single-bucket collisions in both tables.

## All JOB-light hash joins

```sh
cargo test --test hash_join_engine --test joblight_hash_join --test joblight_q1_hash_join
python3 tests/e2e/test_runner.py
```

The Rust checks compare complete result bags for Q1–Q70 against nested loops,
including duplicate title keys, duplicate payload IDs, signed extremes, and 100
generated databases. Engine tests cover two to five inputs, every largest-input
position, empty relations, collisions, and misses followed by later matches.
The e2e fixture independently compares all 70 counts with DuckDB and checks row
limits. These tests do not constitute new Lean correctness proofs.

## Optimized Q46 pilot

```sh
cargo test --test optimized_join_engine --test optimized_q46 --test extraction_checked_add
```

These compare full Q46 bags against nested-loop/hash joins, including strict
year boundaries, duplicates, signed extremes and 300 generated databases.
Engine tests cover dense/sparse lookup, exact semijoin pruning, distinct-key
planning, two to five relations, empty inputs and contiguous payload groups.
The extraction repair test separately preserves overflow/bounds failure order.
