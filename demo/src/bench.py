"""Prepare benchmark data and time Rust and DuckDB independently."""
from dataclasses import dataclass
import filecmp
from functools import cache
import hashlib
from importlib import import_module
import json
import math
import os
from pathlib import Path
import re
from statistics import median
import time

import duckdb

from e2e.duckdb_oracle import csv_select, query_tables, sql_string, table_columns

DEMO = Path(__file__).resolve().parents[1]
ROOT = DEMO.parent
RUST_HARNESSES = Path(__file__).resolve().parent / "rust"
RUNS = 5
BENCH_PROGRESS_PREFIX = "Benchmark: "
JOB_DATA = Path(os.environ.get("DEMO_JOB_DATA", ROOT / "data/imdb/sf1")).resolve()
TPCH_SCALE = float(os.environ.get("DEMO_TPCH_SCALE", ".01"))
TPCH_TABLES = ("customer", "lineitem", "nation", "orders", "part", "partsupp", "region", "supplier")


@dataclass(frozen=True)
class Query:
  benchmark: str
  number: int
  sql: str

  @property
  def proof_target(self):
    return Path(f"VerifiedBespoke/Joblight/Demo/Q{self.number}/CompactRow")


@cache
def catalog():
  tpch_dir = ROOT / "src/tpch/queries_no_agg"
  tpch = sorted((int(path.stem[1:]), path.read_text())
                for path in tpch_dir.glob("q*.sql")
                if re.fullmatch(r"q[1-9][0-9]*", path.stem))
  job = (ROOT / "src/joblight/joblight_no_agg.sql").read_text().splitlines()
  return {(bench, number): Query(bench, number, sql.strip()) for bench, entries in (
    ("joblight", enumerate(job, 1)), ("tpch", tpch)
  ) for number, sql in entries if sql.strip()}


def dataset_id(query):
  if query.benchmark == "tpch":
    identity = f"dbgen:{TPCH_SCALE}"
  else:
    entries = []
    for table in query_tables(query.sql):
      path = JOB_DATA / f"{table}.csv"
      metadata = path.stat()
      entries.append((str(path), metadata.st_size, metadata.st_mtime_ns))
    identity = f"projected_cells:exclude_null_production_year:{entries!r}"
  payload = f"v3:{duckdb.__version__}:{RUNS}:{query.sql}:{identity}"
  return hashlib.sha256(payload.encode()).hexdigest()[:20]


def column_encoding(name, kind):
  if kind == "VARCHAR":
    return f"'s' || hex({name})"
  if kind == "DATE":
    return f"'d' || date_diff('day', DATE '1970-01-01', {name})"
  decimal = re.fullmatch(r"DECIMAL\(\d+,\s*(\d+)\)", kind)
  if decimal:
    return f"'n' || CAST({name} * {10 ** int(decimal[1])} AS BIGINT) || ':{decimal[1]}'"
  if kind in {"TINYINT", "SMALLINT", "INTEGER", "BIGINT", "HUGEINT"}:
    return f"'i' || {name}"
  raise ValueError(f"Unsupported input type {kind} for {name}.")


def joblight_columns(query, schemas):
  contracts = import_module("scripts.contract.gen-joblight-contracts")
  referenced = contracts.referenced_columns(*contracts.catalog_query(query.sql))
  columns = {}
  for table, names in referenced.items():
    schema = schemas[table]
    if any(schema.get(name) != "INTEGER" for name in names):
      raise ValueError(f"JOB-light expected integer columns for {table}: {sorted(names)}")
    columns[table] = [(name, kind) for name, kind in schema.items() if name in names]
  return columns


def prepare(query, directory):
  """Materialize tables before timing and export identical columns for Rust."""
  directory.mkdir(parents=True, exist_ok=True)
  with duckdb.connect(":memory:", config={"threads": 1}) as db:
    if query.benchmark == "joblight":
      schemas = table_columns()
      projected = joblight_columns(query, schemas)
      tables = list(projected)
      for table, fields in projected.items():
        read = csv_select(JOB_DATA, table, schemas[table])
        names = ", ".join(name for name, _ in fields)
        db.execute(f"CREATE TABLE {table} AS SELECT {names} FROM ({read})")
    else:
      if not math.isfinite(TPCH_SCALE) or TPCH_SCALE <= 0:
        raise ValueError("DEMO_TPCH_SCALE must be positive and finite.")
      db.execute("LOAD tpch")
      db.execute("CALL dbgen(sf = ?)", [TPCH_SCALE])
      tables = [name for name in TPCH_TABLES if re.search(rf"\b{name}\b", query.sql, re.I)]

    db.sql(query.sql).execute()
    samples = []
    for _ in range(RUNS):
      start = time.perf_counter_ns()
      result = db.sql(query.sql).execute()
      samples.append((time.perf_counter_ns() - start) / 1e6)
      del result

    columns = {}
    for table in tables:
      schema = [(row[0], row[1]) for row in db.execute(f"DESCRIBE {table}").fetchall()]
      columns[table] = schema
      encodings = [column_encoding(name, kind) for name, kind in schema]
      path = sql_string(directory / f"{table}.tsv")
      db.execute(f"COPY (SELECT {', '.join(encodings)} FROM {table}) TO {path} "
                 "(FORMAT CSV, DELIMITER '\t', HEADER false, NULL 'z')")
  return columns, median(samples)


def tpch_source(columns):
  fields = "".join(f"  pub {table}: Vec<Vec<Cell>>,\n" for table in columns)
  return f"""#[derive(Clone)]
pub enum Cell {{
  Null,
  Int(i64),
  Decimal(i64, u8),
  Text(Vec<u8>),
  Date(i32),
}}

pub struct Db {{
{fields}}}

mod candidate;

pub fn run(db: &Db) -> Vec<Vec<Cell>> {{
  candidate::query(db)
}}
"""


def rust_harness(imports, helpers, fields):
  return f"""use demo_query::{{{imports}}};
{(RUST_HARNESSES / 'runner.rs').read_text()}
{helpers}
fn main() -> Result<(), Box<dyn std::error::Error>> {{
  let root = std::env::args().nth(1).ok_or("data directory required")?;
  let progress = std::env::var_os("LEANDB_BENCH_PROGRESS").is_some();
  if progress {{
    eprintln!("Benchmark: Loading Rust input tables");
  }}
  let db = Db {{
{fields}
  }};
  if let Some(path) = std::env::args().nth(2) {{
    return write_projected_rows(&path, run(&db));
  }}
  measure(progress, || run(&db))
}}
"""


def compact_schema(query, columns):
  contracts = import_module("scripts.contract.gen-joblight-contracts")
  return contracts.demo_compact_schema(*contracts.catalog_query(query.sql), columns)


def compact_types(rows, output):
  definitions = []
  for row_type, names in rows.values():
    fields = "\n".join(f"  pub {name}: {'i32' if name == 'id' else 'Option<i32>'}," for name in names)
    definitions.append(f"pub struct {row_type} {{\n{fields}\n}}")
  fields = "\n".join(f"  pub {table}: Vec<{row_type}>," for table, (row_type, _) in rows.items())
  definitions.append(f"pub struct Db {{\n{fields}\n}}")
  result = "\n".join(f"  pub {name}: i32," for name in output)
  definitions.append(f"pub struct OutputRow {{\n{result}\n}}")
  return "\n\n".join(definitions)


def compact_harness(rows, output):
  imports = ", ".join(["Db", "OutputRow", *(row_type for row_type, _ in rows.values()), "run"])
  fields = []
  for table, (row_type, names) in rows.items():
    members = "\n".join(f"      {name}: {'int' if name == 'id' else 'nullable_int'}(fields)?," for name in names)
    fields.append(f'    {table}: compact_table("{table}", &root, |fields| Ok({row_type} {{\n{members}\n    }}))?,')
  helpers = (RUST_HARNESSES / "compact.rs").read_text()
  output_format = r"\t".join("{}" for _ in output)
  output_fields = ", ".join(f"row.{name}" for name in output)
  helpers += f"""
fn write_projected_rows(path: &str, rows: Vec<OutputRow>) -> Result<(), Box<dyn std::error::Error>> {{
  let mut output = std::io::BufWriter::new(std::fs::File::create(path)?);
  for row in rows {{
    writeln!(output, "{output_format}", {output_fields})?;
  }}
  output.flush()?;
  Ok(())
}}
"""
  return rust_harness(imports, helpers, "\n".join(fields))


def rust_scaffold(query):
  row_type, imports = ("OutputRow", "Db, OutputRow") if query.benchmark == "joblight" else ("Vec<Cell>", "Cell, Db")
  return (f'use crate::{{{imports}}};\n\npub fn query(_db: &Db) -> Vec<{row_type}> {{\n'
          '  todo!("Implement the selected query")\n}\n')


def setup_crate(query, columns, root):
  (root / "src").mkdir(parents=True)
  (root / "Cargo.toml").write_text('[package]\nname = "demo_query"\nversion = "0.1.0"\nedition = "2024"\n'
                                  '\n[profile.release]\noverflow-checks = true\n')
  if query.benchmark == "joblight":
    rows, output = compact_schema(query, columns)
    lib = compact_types(rows, output) + """

mod candidate;

pub fn run(db: &Db) -> Vec<OutputRow> {
  candidate::query(db)
}
"""
    harness = compact_harness(rows, output)
  else:
    lib = tpch_source(columns)
    fields = "\n".join(f'    {table}: table("{table}", &root, read_tpch_row)?,' for table in columns)
    harness = rust_harness("Cell, Db, run", (RUST_HARNESSES / "tpch.rs").read_text(), fields)
  (root / "src/lib.rs").write_text(lib)
  (root / "src/main.rs").write_text(harness)
  path = root / "src/candidate.rs"
  path.write_text(rust_scaffold(query))
  return path


def tsv_scan(path, columns):
  schema = ", ".join(f"'{name}': '{kind}'" for name, kind in columns)
  return (f"read_csv({sql_string(path)}, columns = {{{schema}}}, auto_detect = false, "
          "header = false, delim = '\t', nullstr = 'z', quote = '', escape = '')")


def decode_column(name, kind):
  value = f"substr({name}, 2)"
  if kind == "VARCHAR":
    return f"decode(unhex({value}))"
  if kind == "DATE":
    return f"DATE '1970-01-01' + CAST({value} AS INTEGER)"
  if decimal := re.fullmatch(r"DECIMAL\(\d+,\s*(\d+)\)", kind):
    scale = int(decimal[1])
    factor = "0." + "0" * (scale - 1) + "1" if scale else "1"
    return f"CAST(CAST(split_part({value}, ':', 1) AS BIGINT) * {factor} AS {kind})"
  return f"CAST({value} AS {kind})"


def compare_projected_rows(query, columns, dataset, rust_rows, work):
  """Compare a sorted bag of projected IDs using the exact exported inputs."""
  sql = query.sql.strip().removesuffix(";")
  with duckdb.connect(":memory:", config={"threads": 1, "temp_directory": str(work / "spill")}) as db:
    for table, schema in columns.items():
      scan = tsv_scan(dataset / f"{table}.tsv", [(name, "VARCHAR") for name, _ in schema])
      projection = ", ".join(f"{decode_column(name, kind)} AS {name}"
                             for name, kind in schema)
      db.execute(f"CREATE VIEW {table} AS SELECT {projection} FROM {scan}")
    projected = db.sql(sql)
    result_schema = [(f"id{index}", "BIGINT") for index in range(len(projected.columns))]
    sorted_duckdb = work / "duckdb-sorted.tsv"
    sorted_rust = work / "rust-sorted.tsv"
    options = "(FORMAT CSV, DELIMITER '\t', HEADER false, NULL 'z')"
    expected, = db.execute(f"COPY (SELECT * FROM ({sql}) ORDER BY ALL) TO {sql_string(sorted_duckdb)} {options}").fetchone()
    scan = tsv_scan(rust_rows, result_schema)
    actual, = db.execute(f"COPY (SELECT * FROM {scan} ORDER BY ALL) TO {sql_string(sorted_rust)} {options}").fetchone()
  return expected == actual and filecmp.cmp(sorted_duckdb, sorted_rust, shallow=False), expected, actual


def rust_metrics(path):
  samples = []
  metrics = {"complete": False, "warmup_rows": None, "last_stage": None}
  if path.is_file():
    with path.open() as log:
      for line in log:
        if line.startswith(BENCH_PROGRESS_PREFIX):
          stage = line.removeprefix(BENCH_PROGRESS_PREFIX).strip()
          metrics["last_stage"] = stage
          if count := re.search(r"Warm-up returned (\d+) rows$", stage):
            metrics["warmup_rows"] = int(count[1])
          if sample := re.fullmatch(r"Completed run (\d+) in (\d+) ns", stage):
            if int(sample[1]) == len(samples) + 1 and len(samples) < RUNS:
              samples.append(int(sample[2]))
          continue
        try:
          timings = json.loads(line)
        except ValueError:
          continue
        if isinstance(timings, list) and len(timings) == RUNS and all(type(t) is int and t > 0 for t in timings):
          samples = timings
          metrics["complete"] = True
  metrics["samples_ms"] = [sample / 1e6 for sample in samples]
  return metrics


def rust_time(path):
  metrics = rust_metrics(path)
  if not metrics["complete"]:
    raise ValueError("Invalid Rust execution timings.")
  return median(metrics["samples_ms"])
