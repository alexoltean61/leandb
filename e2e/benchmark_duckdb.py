"""JOB-light DuckDB benchmark: full SELECT results, native profiler latency only."""

import argparse
import fcntl
import json
import math
from pathlib import Path
import statistics
import sys
import tempfile
import time

import duckdb
from duckdb_oracle import csv_select, query_tables, sql_string, table_columns

ROOT = Path(__file__).resolve().parent.parent
SKIPPED_QUERIES = {60}


def load_tables(connection, directory, tables, limit):
    schema = table_columns()
    for table in tables:
        source = csv_select(directory, table, schema[table], limit)
        connection.execute(f'CREATE TABLE {table} AS {source}')
        print(f'Loaded {table}', file=sys.stderr, flush=True)


def measure_query(connection, sql, runs):
    observations = []
    with tempfile.TemporaryDirectory(prefix='duckdb-profile-') as directory:
        for run in range(runs):
            profile_path = Path(directory) / f'{run}.json'
            connection.execute("PRAGMA enable_profiling='json'")
            connection.execute(f'PRAGMA profile_output={sql_string(profile_path)}')
            try:
                # Retain every output row in DuckDB's native result without
                # converting rows to Python objects.
                result = connection.sql(sql).execute()
                columns = len(result.columns)
                del result
            finally:
                connection.execute('PRAGMA disable_profiling')
            profile = json.loads(profile_path.read_text())
            latency = profile['latency']
            rows = profile['rows_returned']
            if not math.isfinite(latency) or latency < 0:
                raise ValueError('DuckDB profile has invalid latency')
            if observations and rows != observations[0]['rows']:
                raise ValueError('Row counts differ between runs')
            observations.append({'run': run, 'warmup': False,
                                 'rows': rows, 'latency': latency})
    return {'rows': rows, 'columns': columns, 'observations': observations,
            'median_seconds': statistics.median(run['latency'] for run in observations)}


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--queries', default='1', help='all or comma-separated query numbers')
    parser.add_argument('--data-dir', type=Path, default=ROOT / 'data/imdb/sf1')
    parser.add_argument('--results-dir', type=Path, default=ROOT / 'results')
    parser.add_argument('--resume', type=Path, help='continue an existing JSON report in place')
    parser.add_argument('--runs', type=int, default=3)
    parser.add_argument('--limit', type=int)
    parser.add_argument('--explain', action='store_true')
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    if args.limit is not None and args.limit < 0:
        parser.error('--limit must be nonnegative')
    workload = (ROOT / 'src/joblight/joblight_no_agg.sql').read_text().splitlines()
    try:
        selected = list(range(1, len(workload) + 1)) if args.queries == 'all' else [
            int(value) for value in args.queries.split(',')]
    except ValueError:
        parser.error('queries must be all or comma-separated integers')
    if not selected or any(query < 1 or query > len(workload) for query in selected):
        parser.error('query numbers must be in 1..=70')
    args.all_queries = selected == list(range(1, len(workload) + 1))
    args.skipped_queries = sorted(SKIPPED_QUERIES.intersection(selected))
    for query in args.skipped_queries:
        print(f'Skipping Q{query} (the previous full-output run was killed).',
              file=sys.stderr, flush=True)
    selected = [query for query in selected if query not in SKIPPED_QUERIES]
    return args, [(q, workload[q - 1].rstrip(';')) for q in selected]


def save_report(path, report):
    temporary = path.with_suffix('.json.tmp')
    temporary.write_text(json.dumps(report, indent=2) + '\n')
    temporary.replace(path)


def report_path(args, queries):
    if args.resume is not None:
        return args.resume.resolve()
    selected = [query for query, _ in queries]
    sample = 'full' if args.limit is None else f'limited-{args.limit}'
    directory = args.results_dir / 'joblight/duckdb' / sample
    directory.mkdir(parents=True, exist_ok=True)
    label = 'all' if args.all_queries else '-'.join(map(str, selected))
    return directory / f'queries-{label}_{time.time_ns()}.json'


def prepare_report(args, queries, path):
    parameters = {
        'workload': 'joblight', 'implementation': 'duckdb',
        'data_dir': str(args.data_dir.resolve()), 'queries': [query for query, _ in queries],
        'limit_per_table': args.limit,
        'exclude_null_production_year': True,
    }
    if args.resume is not None:
        report = json.loads(path.read_text())
        previous = report['parameters']
        previous_selection = [q for q in previous['queries'] if q not in SKIPPED_QUERIES]
        if {**previous, 'queries': previous_selection} != parameters:
            raise ValueError('Resume requires the same query selection, data directory, input limit, and title filter.')
        completed = report['queries']
        if [row['query'] for row in completed] != parameters['queries'][:len(completed)]:
            raise ValueError('Completed results must match the start of the requested query selection.')
        for row, (_, sql) in zip(completed, queries):
            details = row['duckdb']
            if (details['sql'] != sql or details['version'] != duckdb.__version__
                    or details['measured_runs'] != args.runs or details['threads'] != 1
                    or details['warmup_runs'] != 0 or details['primary_metric'] != 'latency'):
                raise ValueError('Resume requires the same SQL, DuckDB version, and measurement settings.')
        report.update(parameters=parameters, status='loading', total_queries=len(queries),
                      executed_queries=len(completed), current_query=None, error=None,
                      load_seconds=sum(row['load_seconds'] for row in completed) if completed else None)
        return report
    return {
        'parameters': parameters,
        'status': 'loading', 'total_queries': len(queries), 'executed_queries': 0,
        'current_query': None, 'load_seconds': None, 'queries': [], 'error': None,
    }


def run_benchmark(args, queries, path, report):
    report['skipped_queries'] = sorted(set(report.get('skipped_queries', ())) | set(args.skipped_queries))
    save_report(path, report)
    print(f'results: {path}', file=sys.stderr, flush=True)
    try:
        print('query,rows,seconds', flush=True)
        for query, sql in queries[report['executed_queries']:]:
            tables = list(dict.fromkeys(query_tables(sql)))
            report.update(current_query=query, status='loading')
            save_report(path, report)
            with duckdb.connect(':memory:', config={'threads': 1}) as connection:
                start = time.perf_counter()
                load_tables(connection, args.data_dir, tables, args.limit)
                load_seconds = time.perf_counter() - start
                report.update(status='running')
                save_report(path, report)
                print(f'running q{query} (duckdb)', file=sys.stderr, flush=True)
                plan = '\n'.join(row[1] for row in connection.execute('EXPLAIN ' + sql).fetchall())
                if args.explain:
                    print(f'Q{query} DuckDB plan:\n{plan}', file=sys.stderr, flush=True)
                details = measure_query(connection, sql, args.runs)
                details.update(version=duckdb.__version__, threads=1, sql=sql, plan=plan,
                               loaded_tables=tables, warmup_runs=0, measured_runs=args.runs,
                               primary_metric='latency',
                               method='Native DuckDB profiler latency of the fully materialized SELECT.')
            rows, seconds = details['rows'], details['median_seconds']
            report['queries'].append({'query': query, 'rows': rows, 'load_seconds': load_seconds,
                                      'execution_seconds': seconds, 'duckdb': details})
            report.update(executed_queries=len(report['queries']), current_query=None,
                          load_seconds=(report['load_seconds'] or 0) + load_seconds)
            save_report(path, report)
            print(f'q{query},{rows},{seconds:.6f}', flush=True)
        report['status'] = 'completed'
    except Exception as error:
        report.update(status='failed', error=str(error), current_query=None)
        print(f'DuckDB benchmark failed: {error}', file=sys.stderr)
    save_report(path, report)
    return 0 if report['status'] == 'completed' else 1


def main():
    args, queries = parse_args()
    if not queries:
        return 0
    try:
        path = report_path(args, queries)
        with path.with_name(f'.{path.name}.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            report = prepare_report(args, queries, path)
            return run_benchmark(args, queries, path, report)
    except (OSError, ValueError, KeyError) as error:
        print(f'DuckDB benchmark could not start: {error}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
