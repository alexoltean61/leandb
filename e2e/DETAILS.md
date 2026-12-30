# IMDb end-to-end runner

Run from the repository root:

```sh
bash scripts/data/download-imdb.sh
cargo run --release --manifest-path e2e/Cargo.toml -- --queries 1 --limit 1000
cargo run --release --manifest-path e2e/Cargo.toml -- --queries 1,2
# Explicitly run the entire workload:
cargo run --release --manifest-path e2e/Cargo.toml -- --queries all
# Chaining hash joins on full IMDb:
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation hash-join --queries all
# Sort-merge Q1 on full IMDb, or the entire sort-merge workload:
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation sort-merge --queries 1
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation sort-merge --queries all
```

The download script fetches https://event.cwi.nl/da/job/imdb.tgz, caches the archive
at `data/imdb/imdb.tgz`, and extracts its CSVs to `data/imdb/sf1`. It resumes partial
downloads and skips completed extractions. An optional first argument overrides the
extraction directory. Allow space for both the archive and extracted data.

The runner uses the `csv` crate to load the six JOB-light tables into Rust vectors.
`--implementation nested-loop|sort-merge|hash-join` selects the implementation
for any of q1–q70, including `--queries all`. Default: nested-loop, q1, full tables. Query files
live separately in `src/joblight/impl/nested-loop/` and `src/joblight/impl/sort-merge/`.
`--data-dir PATH` selects another CSV directory. `--limit N` reads only the first
N records **per table**; this is a smoke run, not the full dataset or a consistent
relational sample. It is not expected to match full-data counts.

Each run creates a JSON report under `results/<workload>/<approach>/<sample>/`.
Full-data runs use `full/`; limited runs use `limited-<N>/`, so full runs sort first:

```text
results/joblight/sort-merge/full/queries-all_<run-id>.json
results/joblight/sort-merge/limited-1000/queries-all_<run-id>.json
results/joblight/nested-loop/full/queries-1_<run-id>.json
results/joblight/hash-join/full/queries-1_<run-id>.json
```

`--results-dir PATH` selects the base directory; the workload/approach/sample
subdirectories are still added. Filenames contain the query selection and a unique
run ID. Join reports record `parameters.implementation`; repeated runs remain
separate files.

The JSON records all input parameters (including the absolute data directory),
`load_seconds`, and one entry per completed query with `query`, `rows`, and
`execution_seconds`. It is saved before loading, when each query starts, after each
query finishes, and when the run completes or returns an error. Monitor
`executed_queries`, `total_queries`, `current_query`, and `status`
(`loading`, `running`, `completed`, or `failed`) for progress. Updates replace the
file atomically, so it remains valid JSON while running. If the process is killed,
completed entries remain and the status shows the last saved state.

Stdout is also CSV (`query,rows,seconds`); progress and the JSON path go to stderr.
The row count is the length of the materialized non-aggregate query result and
corresponds to `COUNT(*)` in `src/joblight/joblight.sql`. Rust query timing includes result
allocation and disposal, but excludes loading and JSON writes. Sort-merge timing
also includes filtering, projection, and sorting; no sorted inputs are cached.
All join implementations materialize every result. Hash-join timing includes
filtering, projection, planning, table construction, probing, and result disposal. Nested-loop full-data runs can take
a very long time; large-output queries can consume substantial memory with either
implementation. Start with `--limit`.

`imdb-schema.sql` is copied from
`/home/stoian/gsl/gsl/src/system/imdb/duckdb/duckdb-imdb-schema.sql`.
Column order and CSV dialect follow that schema and the companion load SQL:
no header, comma delimiter, double-quote quoting, backslash escaping.

## NULL handling

Every query runs on a benchmark input that excludes titles with a missing
`production_year`. The Rust loader and DuckDB apply this filter after taking
the requested CSV row prefix. Counts may differ from runs on the original IMDb
input, including for queries that never reference `production_year`. Reports
record the filter as `exclude_null_production_year`.

The query schema uses plain integers for production years. Other nullable
integers become zero and nullable strings become empty strings. These columns
do not participate in this workload's predicates or output.

The Rust runner has no DuckDB or Parquet dependency. It lives in a separate
Cargo package so CSV dependencies do not enter the library crate used for Lean
extraction. The `duckdb` CLI choice delegates to `benchmark_duckdb.py`, also
runnable directly. That benchmark reports median native profiler `latency`
over three executions by default, including the first. `--runs` changes the
total execution count. See [the quickstart](README.md) for commands and report fields.

## Validation

```sh
python3 -m pip install -r e2e/requirements.txt
python3 tests/e2e/test_runner.py
cargo test
```

The smoke test creates tiny JOB CSVs with NULLs, duplicates, quoted commas,
backslashes, quotes, and embedded newlines. It compares all 70 Rust counts with
DuckDB executing the SQL workload on the same fixture, and checks malformed
input and row limits. The fixture needs no downloaded data; DuckDB is the only Python dependency.

## Validate an IMDb run with DuckDB

```sh
python3 e2e/duckdb_oracle.py results/joblight/sort-merge/full/queries-1_<run-id>.json
```

The validator reads a completed join report, opens its original CSV directory with
explicit column types and JOB quoting/escape rules, applies the same per-table
limit when present, and compares every recorded query count with the original SQL
workload. It supports all join implementations and their query selections, including all
70 queries for each implementation. A mismatch returns a nonzero exit status. By default the validation JSON
is saved under the report's `validation/` subdirectory; `--output PATH` overrides it.
It records the DuckDB version, source report, expected and actual counts, and match
status. The validator does not rerun or time the Rust queries.
