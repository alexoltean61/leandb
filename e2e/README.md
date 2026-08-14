# IMDb e2e

Run from the repository root:

```sh
bash scripts/data/download-imdb.sh
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation hash-join --queries all
```

Rust implementations are `nested-loop` (the default), `sort-merge`, `hash-join`,
and `optimized`. The optimized implementation supports Q24, Q30, Q46, and Q61.

```sh
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation optimized --queries 24,30,46
```

Each Rust query loads and releases its own inputs. Optimized and hash-join runs use
row types containing only the fields the query reads. The JSON report records
`input_layout` for these runs and a separate load time for every query.

Use `--queries 1,2` to select queries, `--data-dir PATH` to select CSV inputs,
or `--limit 1000` for a smoke run using the first 1000 records per table.
`--explain` inspects optimized Q46 plans in a separate untimed pass. For comparisons,
omit `--explain`, repeat runs, and alternate implementation order.

Rust query times include preparation, full output materialization and disposal;
CSV loading and report writes are excluded. Large outputs consume memory.

The DuckDB benchmark uses the Python package and reports native profiler latency:

```sh
python3 -m pip install -r e2e/requirements.txt
python3 e2e/benchmark_duckdb.py --queries 46 --runs 3
python3 e2e/benchmark_duckdb.py --queries all --runs 3
```

It opens a fresh in-memory database per query, loads its required typed tables,
uses one thread, and materializes each full SELECT through
`connection.sql(sql).execute()`. It measures **three executions per query by
default**, including the first. `--runs N` selects the total execution count.
`execution_seconds` is the median of DuckDB's native
JSON profiler `latency` values. Loading and EXPLAIN happen before profiling.
The benchmark does not convert output rows to Python objects or substitute a
count query. Temporary profile files are removed automatically.

The DuckDB runner skips Q60 and records the skip in the JSON report. An `all`
run therefore measures 69 queries. To continue an interrupted run in the same
report, pass the original benchmark arguments and add `--resume REPORT.json`.
Completed queries are preserved and the runner measures the remaining queries.

The shared Rust CLI can launch the same Python benchmark:

```sh
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation duckdb --queries 46 --runs 3
```

This command uses `python3`, or the interpreter specified by `PYTHON`. DuckDB
execution and reporting remain in Python; Cargo has no DuckDB dependency.

Both runners print `query,rows,seconds` CSV to stdout and progress to stderr.
Incremental JSON reports go under `results/joblight/<implementation>/full/`,
or `limited-<N>/`; `--results-dir PATH` changes the base directory. DuckDB
reports identify `primary_metric: "latency"` and retain per-run observations.

Open [exploration.ipynb](exploration.ipynb) to compare saved JSON reports
without running either benchmark. The default paths select Q46 from the full
IMDb comparison under `results/e2e-comparisons/q30-q46-q61/`. For another comparison,
set the query number and both report paths. The notebook skips queries with missing
results and checks that the inputs and row counts agree before showing median query
times.

The DuckDB workload chart has controls above the bars for sorting by execution
time or output tuples, in either direction.

[plot.ipynb](plot.ipynb) renders the Q30, Q46, and Q61 paper figure from saved
benchmark reports and the proof summaries beside the Lean modules. It uses
the median of three executions per query and engine. To refresh the reports,
run these commands from the repository root.

```sh
cargo run --release --manifest-path e2e/Cargo.toml -- --implementation optimized \
  --queries 30,46,61,30,46,61,30,46,61 --results-dir results/e2e-comparisons/q30-q46-q61
python3 e2e/benchmark_duckdb.py --queries 30,46,61 --runs 3 \
  --results-dir results/e2e-comparisons/q30-q46-q61
```

The figure uses Matplotlib with PGF/LaTeX and Palatino and exports a
[PDF](plots/q30-q46-q61-runtime-and-proof.pdf). The inline preview uses `pdftoppm`.

Validate a completed report independently with the SQL row-count oracle:

```sh
python3 e2e/duckdb_oracle.py path/to/report.json
```

The oracle checks counts; it does not measure benchmark latency. Run the e2e
fixture tests, including all 70 queries, with:

```sh
python3 -m unittest discover -s e2e -p 'test_*.py'
```

[Extraction and Lean quickstart](../README.md) · [Runner details](DETAILS.md)
