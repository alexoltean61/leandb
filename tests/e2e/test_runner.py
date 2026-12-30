"""Compare all Rust query counts with SQL on a small, reproducible fixture."""

import csv
import io
import json
from pathlib import Path
import re
import duckdb
import subprocess
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
E2E = ROOT / "e2e"
sys.path.insert(0, str(E2E))
BINARY = E2E / "target/debug/joblight-e2e"
SQL = (ROOT / "src/joblight/joblight.sql").read_text().splitlines()
TABLES = (
  "title", "cast_info", "movie_companies", "movie_info", "movie_info_idx", "movie_keyword"
)


def constants(column):
  return sorted({int(n) for n in re.findall(rf"\b{re.escape(column)}=(\d+)", "\n".join(SQL))})


def fixture():
  rows = {name: [] for name in TABLES}
  text = 'A movie, with "quotes", a \\ slash\nand a newline'
  for movie, year in enumerate((None, 1880, 1950, 1985, 1995, 1998, 2001, 2007, 2012, 2015), 1):
    rows["title"].append([movie, text, None, 1, year, None, None, None, None, None, None, None])
    for role in constants("ci.role_id"):
      rows["cast_info"].append([len(rows["cast_info"]) + 1, movie, movie, None, text, None, role])
    for company in constants("mc.company_id") + [0]:
      for kind in (1, 2):
        rows["movie_companies"].append([len(rows["movie_companies"]) + 1, movie, company, kind, None])
    for table, alias in (("movie_info", "mi"), ("movie_info_idx", "mi_idx")):
      for info_type in constants(f"{alias}.info_type_id"):
        rows[table].append([len(rows[table]) + 1, movie, info_type, text, None])
    for keyword in constants("mk.keyword_id"):
      rows["movie_keyword"].append([len(rows["movie_keyword"]) + 1, movie, keyword])
  # Multiple matching records must retain SQL bag multiplicities.
  for name in TABLES[1:]:
    movie_column = 2 if name == "cast_info" else 1
    duplicate = next(row.copy() for row in rows[name] if row[movie_column] == 8)
    duplicate[0] = len(rows[name]) + 1
    rows[name].append(duplicate)
  return rows


def write_tables(directory, rows):
  for name, records in rows.items():
    with (directory / f"{name}.csv").open("w", newline="") as output:
      writer = csv.writer(output, escapechar="\\", doublequote=False, quoting=csv.QUOTE_ALL)
      writer.writerows(records)


def sql_counts(rows, limit=None):
  with duckdb.connect(":memory:", config={"threads": 4}) as connection:
    connection.execute((E2E / "imdb-schema.sql").read_text())
    for name, records in rows.items():
      placeholders = ",".join("?" for _ in records[0])
      sample = records[:limit]
      if sample:
        connection.executemany(f"INSERT INTO {name} VALUES ({placeholders})", sample)
    connection.execute("DELETE FROM title WHERE production_year IS NULL")
    return [connection.execute(query).fetchone()[0] for query in SQL]


class RunnerTest(unittest.TestCase):
  @classmethod
  def setUpClass(cls):
    subprocess.run(["cargo", "build", "--manifest-path", str(E2E / "Cargo.toml")], check=True)

  def setUp(self):
    self.temporary = tempfile.TemporaryDirectory()
    self.addCleanup(self.temporary.cleanup)
    self.directory = Path(self.temporary.name)
    self.rows = fixture()
    write_tables(self.directory, self.rows)

  def run_queries(self, *args):
    return subprocess.run(
      [str(BINARY), "--data-dir", str(self.directory),
       "--results-dir", str(self.directory / "results"), *args],
      capture_output=True, text=True, timeout=30
    )

  def assert_counts(self, limit=None, implementation="nested-loop", queries=None):
    selected = list(range(1, 71)) if queries is None else queries
    args = ["--queries", ",".join(map(str, selected)), "--implementation", implementation]
    if limit is not None:
      args += ["--limit", str(limit)]
    result = self.run_queries(*args)
    self.assertEqual(result.returncode, 0, result.stderr)
    output = list(csv.DictReader(io.StringIO(result.stdout)))
    self.assertEqual([row["query"] for row in output], [f"q{n}" for n in selected])
    counts = sql_counts(self.rows, limit)
    expected = [counts[q - 1] for q in selected]
    self.assertEqual([int(row["rows"]) for row in output], expected)
    reports = list((self.directory / "results").rglob("*.json"))
    self.assertEqual(len(reports), 1)
    sample = "full" if limit is None else f"limited-{limit}"
    self.assertEqual(reports[0].parent, self.directory / "results" / "joblight" / implementation / sample)
    report = json.loads(reports[0].read_text())
    self.assertEqual(report["status"], "completed")
    self.assertEqual(report["total_queries"], len(selected))
    self.assertEqual(report["executed_queries"], len(selected))
    self.assertIsNone(report["current_query"])
    self.assertIsNone(report["error"])
    parameters = {
      "workload": "joblight",
      "implementation": implementation,
      "data_dir": str(self.directory.resolve()),
      "queries": selected,
      "limit_per_table": limit,
      "exclude_null_production_year": True,
    }
    if implementation.startswith("optimized") or implementation == "hash-join":
      parameters["input_layout"] = "compact"
    self.assertEqual(report["parameters"], parameters)
    self.assertGreaterEqual(report["load_seconds"], 0)
    self.assertEqual([row["rows"] for row in report["queries"]], expected)
    self.assertEqual([row["query"] for row in report["queries"]], selected)
    for timing, printed in zip(report["queries"], output):
      self.assertGreaterEqual(timing["load_seconds"], 0)
      self.assertGreaterEqual(timing["execution_seconds"], 0)
      self.assertAlmostEqual(timing["execution_seconds"], float(printed["seconds"]), places=6)
    self.assertAlmostEqual(report["load_seconds"], sum(q["load_seconds"] for q in report["queries"]))
    if limit is None and queries is None:
      self.assertGreater(sum(count > 0 for count in expected), 50)
    return reports[0]

  def test_all_queries_match_sql(self):
    self.assert_counts()

  def test_all_sort_merge_queries_match_sql(self):
    self.assert_counts(implementation="sort-merge")

  def test_hash_join_q1_matches_sql_and_validates_report(self):
    from duckdb_oracle import validate
    report = self.assert_counts(implementation="hash-join", queries=[1])
    validation = validate(report)
    self.assertTrue(validation["matched"])
    self.assertEqual(len(validation["queries"]), 1)

  def test_hash_join_q1_row_limit_matches_sql(self):
    self.assert_counts(limit=3, implementation="hash-join", queries=[1])

  def test_hash_join_q46_matches_sql(self):
    (self.directory / "movie_companies.csv").unlink()
    (self.directory / "movie_keyword.csv").unlink()
    self.assert_counts(implementation="hash-join", queries=[46])

  def test_hash_join_q1_empty_tables(self):
    for name in TABLES:
      (self.directory / f"{name}.csv").write_text("")
    self.assert_counts(limit=0, implementation="hash-join", queries=[1])

  def test_optimized_q46_matches_sql(self):
    self.assert_counts(implementation="optimized", queries=[46])

  def test_optimized_q24_matches_sql_with_projected_input(self):
    for table in ("movie_info", "movie_info_idx", "movie_keyword"):
      (self.directory / f"{table}.csv").unlink()
    self.assert_counts(implementation="optimized", queries=[24])

  def test_optimized_q30_matches_sql_with_projected_input(self):
    self.rows["title"][3][4] = 1990
    self.rows["title"][4][4] = 1991
    write_tables(self.directory, self.rows)
    for table in ("movie_info", "movie_info_idx", "movie_keyword"):
      (self.directory / f"{table}.csv").unlink()
    self.assert_counts(implementation="optimized", queries=[30])

  def test_optimized_q46_limited_and_empty_inputs(self):
    self.assert_counts(implementation="optimized", queries=[46], limit=0)

  def test_optimized_q61_matches_sql_with_projected_input(self):
    (self.directory / "movie_companies.csv").unlink()
    self.assert_counts(implementation="optimized", queries=[61])

  def test_optimized_rejects_unsupported_queries_before_loading(self):
    result = self.run_queries("--implementation", "optimized", "--queries", "all")
    self.assertNotEqual(result.returncode, 0)
    self.assertIn("optimized supports Q24, Q30, Q46, and Q61", result.stderr)
    self.assertFalse((self.directory / "results").exists())

  def test_all_hash_join_queries_match_sql(self):
    self.assert_counts(implementation="hash-join")

  def test_each_hash_join_query_matches_sql_with_its_own_projection(self):
    expected = sql_counts(self.rows)
    for query, count in enumerate(expected, 1):
      with self.subTest(query=query):
        result = self.run_queries("--implementation", "hash-join", "--queries", str(query))
        self.assertEqual(result.returncode, 0, result.stderr)
        row, = csv.DictReader(io.StringIO(result.stdout))
        self.assertEqual(int(row["rows"]), count)

  def test_hash_join_q1_skips_unused_tables_and_columns(self):
    for table in ("cast_info", "movie_info", "movie_keyword"):
      (self.directory / f"{table}.csv").unlink()
    titles = [row.copy() for row in self.rows["title"]]
    for row in titles:
      row[3] = "unused integer"
      if row[4] is not None:
        row[4] = "unused integer"
    write_tables(self.directory, {"title": titles})
    self.assert_counts(implementation="hash-join", queries=[1])

  def test_all_hash_join_queries_row_limit_matches_sql(self):
    self.assert_counts(limit=3, implementation="hash-join")

  def test_hash_join_all_selection_is_supported(self):
    result = self.run_queries("--queries", "all", "--implementation", "hash-join")
    self.assertEqual(result.returncode, 0, result.stderr)
    report, = (self.directory / "results/joblight/hash-join/full").glob("*.json")
    self.assertEqual(json.loads(report.read_text())["executed_queries"], 70)

  def test_duckdb_validator_checks_all_reported_queries_and_mismatches(self):
    from duckdb_oracle import validate
    result = self.run_queries("--implementation", "sort-merge", "--queries", "all")
    self.assertEqual(result.returncode, 0, result.stderr)
    report_path, = (self.directory / "results/joblight/sort-merge/full").glob("*.json")
    validation = validate(report_path)
    self.assertEqual(validation["oracle"], "DuckDB")
    self.assertTrue(validation["matched"])
    self.assertEqual(len(validation["queries"]), 70)
    report = json.loads(report_path.read_text())
    report["queries"][0]["rows"] += 1
    report_path.write_text(json.dumps(report))
    self.assertFalse(validate(report_path)["matched"])

  def test_sort_merge_row_limit_matches_same_sql_sample(self):
    self.assert_counts(limit=3, implementation="sort-merge")

  def test_sort_merge_empty_tables(self):
    for name in TABLES:
      (self.directory / f"{name}.csv").write_text("")
    self.assert_counts(limit=0, implementation="sort-merge")

  def test_default_implementation_is_nested_loop(self):
    result = self.run_queries("--limit", "3")
    self.assertEqual(result.returncode, 0, result.stderr)
    report_path, = (self.directory / "results/joblight/nested-loop/limited-3").glob("queries-1_*.json")
    report = json.loads(report_path.read_text())
    self.assertEqual(report["parameters"]["implementation"], "nested-loop")

  def test_invalid_implementation(self):
    result = self.run_queries("--implementation", "unknown")
    self.assertNotEqual(result.returncode, 0)
    self.assertIn("implementation must be nested-loop, sort-merge, hash-join, optimized, or duckdb", result.stderr)

  def test_row_limit_matches_same_sql_sample(self):
    self.assert_counts(limit=3)

  def test_empty_tables(self):
    for name in TABLES:
      (self.directory / f"{name}.csv").write_text("")
    self.assert_counts(limit=0)

  def test_repeated_runs_get_distinct_reports(self):
    for _ in range(2):
      result = self.run_queries("--queries", "1,2", "--limit", "3")
      self.assertEqual(result.returncode, 0, result.stderr)
    reports = list((self.directory / "results/joblight/nested-loop/limited-3").glob("queries-1-2_*.json"))
    self.assertEqual(len(reports), 2)

  def test_invalid_integer_reports_file_and_record(self):
    self.rows["title"][1][0] = "invalid"
    write_tables(self.directory, self.rows)
    result = self.run_queries()
    self.assertNotEqual(result.returncode, 0)
    self.assertIn("title.csv record 2: column 1", result.stderr)
    report_path, = (self.directory / "results").rglob("*.json")
    report = json.loads(report_path.read_text())
    self.assertEqual(report["status"], "failed")
    self.assertEqual(report["executed_queries"], 0)
    self.assertIn("title.csv record 2: column 1", report["error"])

  def test_wrong_column_count(self):
    (self.directory / "title.csv").write_text("1,broken\n")
    result = self.run_queries()
    self.assertNotEqual(result.returncode, 0)
    self.assertIn("expected 12 fields", result.stderr)

  def test_invalid_query(self):
    result = self.run_queries("--queries", "71")
    self.assertNotEqual(result.returncode, 0)
    self.assertIn("1..=70", result.stderr)

  def test_download_script_extracts_cached_archive(self):
    archive = self.directory / "imdb.tgz"
    destination = self.directory / "sf1"
    with tarfile.open(archive, "w:gz") as bundle:
      for name in TABLES:
        bundle.add(self.directory / f"{name}.csv", arcname=f"imdb/{name}.csv")
    command = ["bash", str(ROOT / "scripts" / "data" / "download-imdb.sh"), str(destination)]
    subprocess.run(command, check=True, capture_output=True)
    for name in TABLES:
      self.assertEqual(
        (destination / f"{name}.csv").read_bytes(),
        (self.directory / f"{name}.csv").read_bytes()
      )
    result = subprocess.run(command, check=True, capture_output=True, text=True)
    self.assertIn("already extracted", result.stdout)


if __name__ == "__main__":
  unittest.main()
