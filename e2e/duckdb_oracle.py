"""Validate a completed JOB-light timing report against DuckDB on the same CSVs."""

import argparse
import csv
import json
from pathlib import Path
import re
import time

import duckdb

ROOT = Path(__file__).resolve().parent.parent


def sql_string(value):
    return "'" + str(value).replace("'", "''") + "'"


def table_columns():
    schema = (ROOT / "e2e/imdb-schema.sql").read_text()
    result = {}
    for table, body in re.findall(r"CREATE TABLE (\w+)\s*\((.*?)\);", schema, re.S):
        columns = {}
        for line in body.splitlines():
            match = re.match(r"\s*(\w+)\s+(integer|text|character varying)\b", line)
            if match:
                column, kind = match.groups()
                columns[column] = "INTEGER" if kind == "integer" else "VARCHAR"
        result[table] = columns
    return result


def row_ending(path):
    # Inspect the end of one logical record, rather than a newline inside quoted
    # text. DuckDB's default LF setting rejects strict CSV with CRLF row endings
    # and embedded LF text; the fixture deliberately exercises that combination.
    chunks = []
    with path.open(newline="") as source:
        def lines():
            for line in source:
                chunks.append(line)
                yield line
        next(csv.reader(lines(), escapechar="\\", doublequote=False), None)
    return r"\r\n" if chunks and chunks[-1].endswith("\r\n") else r"\n"


def query_tables(sql):
    """Base tables in the fixed, comma-joined JOB-light SQL workload."""
    source = sql.split(" FROM ", 1)[1].split(" WHERE ", 1)[0]
    return [relation.split()[0] for relation in source.split(",")]


def csv_select(directory, table, columns, limit=None, *, exclude_null_production_year=True):
    """Read a typed JOB CSV with the same dialect and optional prefix limit."""
    path = directory / f"{table}.csv"
    declaration = ", ".join(
        f"{sql_string(name)}: {sql_string(kind)}" for name, kind in columns.items()
    )
    sample = "" if limit is None else f" LIMIT {limit}"
    source = (
        f"SELECT * FROM read_csv({sql_string(path)}, columns={{{declaration}}}, "
        "auto_detect=false, header=false, delim=',', quote='\"', "
        f"escape={sql_string(chr(92))}, new_line={sql_string(row_ending(path))}, nullstr=''){sample}"
    )
    if table == "title" and exclude_null_production_year:
        return f"SELECT * FROM ({source}) WHERE production_year IS NOT NULL"
    return source


def validate(report_path):
    start = time.perf_counter()
    report_path = Path(report_path)
    report = json.loads(report_path.read_text())
    parameters = report["parameters"]
    if report["status"] != "completed":
        raise ValueError("a completed runner report is required")
    if parameters.get("workload", "joblight") != "joblight":
        raise ValueError("this validator expects the joblight join workload")
    data = Path(parameters["data_dir"])
    limit = parameters["limit_per_table"]
    if limit is not None and (not isinstance(limit, int) or limit < 0):
        raise ValueError("limit_per_table must be null or a nonnegative integer")
    sql = (ROOT / "src/joblight/joblight.sql").read_text().splitlines()
    timings = report["queries"]
    if [q["query"] for q in timings] != parameters["queries"]:
        raise ValueError("completed query list does not match the report parameters")
    required = set()
    for timing in timings:
        query = timing["query"]
        if not 1 <= query <= 70:
            raise ValueError(f"invalid query number: {query}")
        required.update(query_tables(sql[query - 1]))

    columns = table_columns()
    results = []
    with duckdb.connect(":memory:", config={"threads": 4}) as connection:
        for table in sorted(required):
            # Views keep validation separate from benchmark materialization.
            source = csv_select(
                data, table, columns[table], limit,
                exclude_null_production_year=parameters.get("exclude_null_production_year", False),
            )
            connection.execute(f"CREATE VIEW {table} AS {source}")
        for timing in timings:
            query = timing["query"]
            expected = connection.execute(sql[query - 1]).fetchone()[0]
            actual = timing["rows"]
            results.append({
                "query": query,
                "expected_rows": expected,
                "actual_rows": actual,
                "matched": expected == actual,
            })
    return {
        "oracle": "DuckDB",
        "duckdb_version": duckdb.__version__,
        "source_report": str(report_path.resolve()),
        "parameters": parameters,
        "matched": all(query["matched"] for query in results),
        "queries": results,
        "validation_seconds": time.perf_counter() - start,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="completed e2e runner JSON report")
    parser.add_argument("--output", type=Path, help="write validation JSON to this path")
    args = parser.parse_args()
    result = validate(args.report)
    output = args.output or args.report.parent / "validation" / args.report.name
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"DuckDB validation: {'PASS' if result['matched'] else 'FAIL'} ({output})")
    for query in result["queries"]:
        print(f"q{query['query']}: Rust={query['actual_rows']}, DuckDB={query['expected_rows']}")
    return 0 if result["matched"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
