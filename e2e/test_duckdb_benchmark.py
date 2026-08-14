"""Validate the unified e2e DuckDB implementation against the SQL oracle."""

import csv
import io
import json
import os
import statistics
import sys
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_runner import BINARY, E2E, fixture, sql_counts, write_tables
from duckdb_oracle import query_tables


class DuckDBBenchmarkTest(unittest.TestCase):
  @classmethod
  def setUpClass(cls):
    subprocess.run(['cargo', 'build', '--manifest-path', str(E2E / 'Cargo.toml')], check=True)

  def setUp(self):
    self.temporary = tempfile.TemporaryDirectory()
    self.addCleanup(self.temporary.cleanup)
    self.directory = Path(self.temporary.name)
    self.rows = fixture()
    write_tables(self.directory, self.rows)
    self.output = self.directory / 'results'

  def run_benchmark(self, *args):
    return subprocess.run(
      [str(BINARY), '--implementation', 'duckdb', '--runs', '1',
       '--data-dir', str(self.directory), '--results-dir', str(self.output), *args],
      env={**os.environ, 'PYTHON': sys.executable},
      capture_output=True, text=True, timeout=60)

  def read_report(self):
    path, = self.output.rglob('*.json')
    self.assertIn('duckdb', path.parts)
    return json.loads(path.read_text())

  def test_all_queries_have_independent_results_matching_sql(self):
    counts = sql_counts(self.rows)
    selected = [query for query in range(1, 71) if query != 60]
    expected = [counts[query - 1] for query in selected]
    result = self.run_benchmark('--queries', 'all')
    self.assertEqual(result.returncode, 0, result.stderr)
    report = self.read_report()
    self.assertEqual(report['status'], 'completed')
    self.assertEqual(report['parameters']['implementation'], 'duckdb')
    self.assertEqual(report['executed_queries'], 69)
    self.assertEqual(report['skipped_queries'], [60])
    self.assertEqual([query['query'] for query in report['queries']], selected)
    self.assertEqual([query['rows'] for query in report['queries']], expected)
    printed = list(csv.DictReader(io.StringIO(result.stdout)))
    self.assertEqual([int(row['rows']) for row in printed], expected)
    self.assertEqual({query['duckdb']['columns'] for query in report['queries']}, {2, 3, 4, 5})
    for query in report['queries']:
      with self.subTest(query=query['query']):
        details = query['duckdb']
        self.assertEqual(details['loaded_tables'], query_tables(details['sql']))
        self.assertGreaterEqual(query['load_seconds'], 0)
        self.assertEqual(details['threads'], 1)
        self.assertEqual(details['version'], '1.5.6')
        self.assertNotIn('COUNT(', details['sql'].upper())
        self.assertEqual(details['primary_metric'], 'latency')
        for run in details['observations']:
          self.assertGreaterEqual(run['latency'], 0)
          self.assertEqual(set(run), {'run', 'warmup', 'rows', 'latency'})
        self.assertEqual(details['warmup_runs'], 0)
        self.assertEqual(details['measured_runs'], 1)
        self.assertTrue(details['plan'].strip())
        self.assertEqual([run['warmup'] for run in details['observations']], [False])
        self.assertEqual([run['rows'] for run in details['observations']], [query['rows']])
        self.assertEqual(query['execution_seconds'], details['median_seconds'])
        self.assertEqual(query['execution_seconds'],
                         details['observations'][0]['latency'])

  def test_single_query_loads_only_its_tables_and_explains(self):
    for table in ['movie_companies', 'movie_keyword']:
      (self.directory / f'{table}.csv').unlink()
    result = self.run_benchmark('--queries', '46', '--explain')
    self.assertEqual(result.returncode, 0, result.stderr)
    report = self.read_report()
    query, = report['queries']
    self.assertEqual(query['query'], 46)
    self.assertEqual(query['rows'], sql_counts(self.rows)[45])
    self.assertEqual(set(query['duckdb']['loaded_tables']),
                     {'title', 'movie_info', 'movie_info_idx', 'cast_info'})
    self.assertIn('Q46 DuckDB plan:', result.stderr)

  def test_selected_queries_preserve_order_and_row_limit(self):
    result = self.run_benchmark('--queries', '70,1,60,46', '--limit', '3')
    self.assertEqual(result.returncode, 0, result.stderr)
    report = self.read_report()
    self.assertEqual(report['parameters']['limit_per_table'], 3)
    self.assertEqual(report['skipped_queries'], [60])
    self.assertEqual([query['query'] for query in report['queries']], [70, 1, 46])
    expected = sql_counts(self.rows, limit=3)
    self.assertEqual([query['rows'] for query in report['queries']],
                     [expected[query - 1] for query in [70, 1, 46]])

  def test_empty_input_tables(self):
    for table in self.rows:
      (self.directory / f'{table}.csv').write_text('')
    result = self.run_benchmark('--queries', '1,46,70', '--limit', '0')
    self.assertEqual(result.returncode, 0, result.stderr)
    self.assertEqual([query['rows'] for query in self.read_report()['queries']], [0, 0, 0])

  def test_load_failure_is_saved_in_shared_report(self):
    (self.directory / 'title.csv').unlink()
    result = self.run_benchmark('--queries', '46')
    self.assertNotEqual(result.returncode, 0)
    report = self.read_report()
    self.assertEqual(report['status'], 'failed')
    self.assertEqual(report['executed_queries'], 0)
    self.assertIn('title.csv', report['error'])

  def test_repeated_runs_report_native_latency_median(self):
    result = self.run_benchmark('--queries', '46', '--runs', '3')
    self.assertEqual(result.returncode, 0, result.stderr)
    query, = self.read_report()['queries']
    details = query['duckdb']
    measured = details['observations']
    self.assertEqual(details['measured_runs'], 3)
    self.assertEqual([run['warmup'] for run in measured], [False, False, False])
    self.assertEqual(query['execution_seconds'], statistics.median(run['latency'] for run in measured))

  def test_direct_python_entrypoint(self):
    result = subprocess.run(
      [sys.executable, str(E2E / 'benchmark_duckdb.py'), '--queries', '46', '--runs', '1',
       '--data-dir', str(self.directory), '--results-dir', str(self.output)],
      capture_output=True, text=True, timeout=60)
    self.assertEqual(result.returncode, 0, result.stderr)
    self.assertEqual(self.read_report()['queries'][0]['rows'], sql_counts(self.rows)[45])

  def test_resume_skips_q60_and_appends_without_repeating_completed_queries(self):
    result = self.run_benchmark('--queries', '1')
    self.assertEqual(result.returncode, 0, result.stderr)
    path, = self.output.rglob('*.json')
    previous = self.read_report()
    previous['parameters']['queries'] = [1, 60, 61]
    previous.update(status='running', current_query=60, total_queries=3,
                    load_seconds=previous['load_seconds'] + 100)
    path.write_text(json.dumps(previous))
    command = [sys.executable, str(E2E / 'benchmark_duckdb.py'), '--queries', '1,60,61',
               '--data-dir', str(self.directory), '--resume', str(path)]
    rejected = subprocess.run([*command, '--runs', '2'], capture_output=True, text=True, timeout=60)
    self.assertNotEqual(rejected.returncode, 0)
    self.assertIn('same SQL, DuckDB version, and measurement settings', rejected.stderr)
    self.assertEqual(self.read_report(), previous)
    result = subprocess.run([*command, '--runs', '1'], capture_output=True, text=True, timeout=60)
    self.assertEqual(result.returncode, 0, result.stderr)
    self.assertIn('Skipping Q60', result.stderr)
    self.assertNotIn('running q1 ', result.stderr)
    report = self.read_report()
    self.assertEqual(report['status'], 'completed')
    self.assertEqual(report['executed_queries'], 2)
    self.assertEqual(report['skipped_queries'], [60])
    self.assertEqual(report['queries'][0], previous['queries'][0])
    self.assertEqual([row['query'] for row in report['queries']], [1, 61])
    self.assertAlmostEqual(report['load_seconds'], sum(row['load_seconds'] for row in report['queries']))

  def test_q60_only_skips_without_loading(self):
    result = self.run_benchmark('--queries', '60')
    self.assertEqual(result.returncode, 0, result.stderr)
    self.assertIn('Skipping Q60', result.stderr)
    self.assertFalse(self.output.exists())

  def test_materializes_late_output_expressions_without_fetching(self):
    import duckdb
    from benchmark_duckdb import measure_query
    with duckdb.connect(':memory:', config={'threads': 1}) as connection:
      with self.assertRaisesRegex(duckdb.Error, 'must evaluate last row'):
        measure_query(connection,
          "SELECT CASE WHEN i=999999 THEN error('must evaluate last row') ELSE i END FROM range(1000000) t(i)", 1)

  def test_invalid_runs_fail_before_loading(self):
    result = self.run_benchmark('--runs', '0')
    self.assertNotEqual(result.returncode, 0)
    self.assertIn('--runs must be positive', result.stderr)
    self.assertFalse(self.output.exists())


if __name__ == '__main__':
  unittest.main()
