"""Prepare benchmark data and time Rust and DuckDB independently."""
from dataclasses import dataclass
import filecmp
from functools import cache
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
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
TITLE_YEAR = ("title", "titles", ("id", "production_year"))
TITLE_IDS = ("title", "title_ids", ("id",))
COMPANIES = ("movie_companies", "movie_companies", ("movie_id", "id"))
CAST_PAIRS = ("cast_info", "cast_infos", ("movie_id", "id"))
INFO = ("movie_info", "movie_infos", ("id", "movie_id", "info_type_id"))
INFO_IDX = ("movie_info_idx", "movie_info_idxs", ("id", "movie_id", "info_type_id"))
NATIVE_LAYOUTS = {
  24: ((TITLE_IDS, "id"), (COMPANIES, "(movie_id, id)"),
       (("cast_info", "cast_infos", ("id", "movie_id", "role_id")), "CastRow { id, movie_id, role_id }")),
  30: ((TITLE_YEAR, "TitleRow { id, production_year }"),
       (CAST_PAIRS, "(movie_id, id)"), (COMPANIES, "(movie_id, id)")),
  46: ((TITLE_YEAR, "Title { id, production_year }"),
       (INFO, "MovieInfo { id, movie_id, info_type_id }"),
       (INFO_IDX, "MovieInfo { id, movie_id, info_type_id }"),
       (("cast_info", "cast_infos", ("id", "movie_id")), "CastInfo { id, movie_id }")),
  61: ((TITLE_IDS, "id"), (INFO, "MovieInfo { id, movie_id, info_type_id }"),
       (INFO_IDX, "MovieInfo { id, movie_id, info_type_id }"),
       (CAST_PAIRS, "(movie_id, id)"),
       (("movie_keyword", "movie_keywords", ("movie_id", "id")), "(movie_id, id)")),
}
TPCH_TABLES = ("customer", "lineitem", "nation", "orders", "part", "partsupp", "region", "supplier")


@dataclass(frozen=True)
class Query:
  benchmark: str
  number: int
  sql: str

  @property
  def native(self):
    return self.benchmark == "joblight" and self.number in NATIVE_LAYOUTS

  @property
  def native_file(self):
    return Path(f"src/joblight/impl/optimized/compact/q{self.number}.rs")

  @property
  def native_target(self):
    return Path(f"VerifiedBespoke/Joblight/Optimized/Q{self.number}/CompactRow")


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
    identity = repr(entries)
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


def prepare(query, directory):
  """Materialize tables before timing and export identical columns for Rust."""
  directory.mkdir(parents=True, exist_ok=True)
  with duckdb.connect(":memory:", config={"threads": 1}) as db:
    if query.benchmark == "joblight":
      tables = query_tables(query.sql)
      schemas = table_columns()
      native = {table: fields for (table, _, fields), _ in NATIVE_LAYOUTS.get(query.number, ())}
      for table in tables:
        read = csv_select(JOB_DATA, table, schemas[table], exclude_null_production_year=False)
        if query.native:
          names = ", ".join(native[table])
        else:
          names = ", ".join(name for name, kind in schemas[table].items() if kind == "INTEGER")
        sql = f"CREATE TABLE {table} AS SELECT {names} FROM ({read})"
        if query.native:
          sql += " WHERE " + " AND ".join(f"{field} IS NOT NULL" for field in native[table])
        db.execute(sql)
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
      encodings = [column_encoding(name, kind) if not query.native else name for name, kind in schema]
      path = sql_string(directory / f"{table}.tsv")
      db.execute(f"COPY (SELECT {', '.join(encodings)} FROM {table}) TO {path} "
                 "(FORMAT CSV, DELIMITER '\t', HEADER false, NULL 'z')")
  return columns, median(samples)


def generic_source(columns):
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


def generic_harness(columns):
  fields = "\n".join(f'    {table}: table("{table}", &root)?,' for table in columns)
  return f"""use demo_query::{{Cell, Db, run}};
{(RUST_HARNESSES / 'runner.rs').read_text()}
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


def rust_scaffold(query):
  if not query.native:
    return ('use crate::{Cell, Db};\n\npub fn query(_db: &Db) -> Vec<Vec<Cell>> {\n'
            '  todo!("Implement the selected query")\n}\n', "")
  original = (ROOT / query.native_file).read_text()
  abi = re.findall(r"(?m)^use crate::schema::[^;]+;|^pub struct \w+ \{\n[^}]+\}", original)
  signature = re.search(rf"(?m)^pub fn q{query.number}_compact\([^\n]+\) -> Vec<(\w+)>", original)
  if not abi or signature is None:
    raise ValueError(f"Could not read the fixed compact Rust interface for Q{query.number}.")
  schema = (ROOT / "src/joblight/impl/schema.rs").read_text()
  row = re.search(rf"(?m)^pub struct {signature[1]} \{{\n[^}}]+\}}", schema)
  if row is None:
    raise ValueError(f"Could not read the result row {signature[1]} for Q{query.number}.")
  stub = signature[0] + ' {\n  todo!("Implement the selected query")\n}'
  return "\n\n".join([*abi, stub]) + "\n", re.sub(r"(?m)^    ", "  ", row[0]) + "\n"


def setup_crate(query, columns, root):
  stub, row = rust_scaffold(query)
  if query.native:
    (root / "src/joblight/impl").mkdir(parents=True)
    (root / "src/main.rs").touch()
    shutil.copyfile(ROOT / "Cargo.toml", root / "Cargo.toml")
    shutil.copyfile(ROOT / "Cargo.lock", root / "Cargo.lock")
    write_harness(query, columns, root, row)
    path = root / query.native_file
    compact = path.parent
    optimized = compact.parent
    implementation = optimized.parent
    compact.mkdir(parents=True)
    (implementation / "lib.rs").write_text("pub mod schema;\npub mod optimized;\n")
    (implementation / "schema.rs").write_text(row)
    (optimized / "mod.rs").write_text("pub mod compact;\n")
    (compact / "mod.rs").write_text(f"pub mod q{query.number};\n")
    path.write_text(stub)
    return path
  (root / "src").mkdir(parents=True)
  (root / "Cargo.toml").write_text('[package]\nname = "demo_query"\nversion = "0.1.0"\nedition = "2024"\n')
  (root / "src/lib.rs").write_text(generic_source(columns))
  write_harness(query, columns, root)
  path = root / "src/candidate.rs"
  path.write_text(stub)
  return path


def write_harness(query, columns, root, result_row=""):
  if query.native:
    if not result_row:
      _, result_row = rust_scaffold(query)
    output_fields = re.findall(r"(?m)^\s*pub (\w+): i32,", result_row)
    if not output_fields:
      raise ValueError("The compact result row has no projected ID fields.")
    fields = "\n".join(f'    {field}: load(&root, "{table}", |[{", ".join(names)}]| {row})?,'
                       for (table, field, names), row in NATIVE_LAYOUTS[query.number])
    path = root / "src/bin/demo_query.rs"
    output_format = '"' + r"\t".join(["{}"] * len(output_fields)) + '"'
    source = ((RUST_HARNESSES / "native.rs.in").read_text().replace("{QUERY}", str(query.number))
              .replace("{FIELDS}", fields).replace("{OUTPUT_FORMAT}", output_format)
              .replace("{OUTPUT_FIELDS}", ", ".join(f"row.{field}" for field in output_fields)))
  else:
    path = root / "src/main.rs"
    source = generic_harness(columns)
  path.parent.mkdir(parents=True, exist_ok=True)
  if not path.is_file() or path.read_text() != source:
    path.write_text(source)


def tsv_scan(path, columns):
  schema = ", ".join(f"'{name}': '{kind}'" for name, kind in columns)
  return (f"read_csv({sql_string(path)}, columns = {{{schema}}}, auto_detect = false, "
          "header = false, delim = '\t', nullstr = 'z', quote = '', escape = '')")


def decode_column(name, kind, *, encoded):
  if not encoded:
    return f"CAST({name} AS {kind})"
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
      projection = ", ".join(f"{decode_column(name, kind, encoded=not query.native)} AS {name}"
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
