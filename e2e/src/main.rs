mod loader;
mod queries;
mod results;

use std::{error::Error, time::Instant};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

enum Input {
  Full(joblight::schema::Db),
  CompactQ24(joblight::optimized::compact::q24::CompactDb),
  CompactQ30(joblight::optimized::compact::q30::CompactDb),
  CompactQ46(joblight::optimized::compact::q46::CompactDb),
  CompactQ61(joblight::optimized::compact::q61::CompactDb),
  CompactHashJoin(joblight_compact_hash_join::Input),
}

enum InputLayout {
  Full,
  Compact,
}

fn main() -> Result<()> {
  let mut args = std::env::args().skip(1);
  let mut dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../data/imdb/sf1");
  let mut results_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../results");
  let mut implementation = queries::Implementation::NestedLoop;
  let mut queries = vec![1];
  let mut limit = None;
  let mut explain = false;
  let mut runs = None;
  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--help" | "-h" => {
        println!(
          "joblight-e2e [--workload joblight] [--implementation nested-loop|sort-merge|hash-join|optimized|duckdb] [--explain] [--data-dir PATH] [--queries 1,2,...|all] [--limit N] [--results-dir PATH] [--runs N]\n\
          Defaults: data/imdb/sf1, nested-loop, query 1, all rows.\n\
          Optimized and hash-join runs use compact input.\n\
          DuckDB: one thread, --runs total executions per query (default 3).\n\
          --limit takes the first N rows of each table for a smoke run; it is not SF1."
        );
        return Ok(());
      }
      "--explain" => explain = true,
      "--workload" => {
        if args.next().ok_or("missing --workload value")? != "joblight" {
          return Err("workload must be joblight".into());
        }
      }
      "--implementation" => {
        implementation = match args
          .next()
          .ok_or("missing --implementation value")?
          .as_str()
        {
          "nested-loop" => queries::Implementation::NestedLoop,
          "sort-merge" => queries::Implementation::SortMerge,
          "hash-join" => queries::Implementation::HashJoin,
          "optimized" => queries::Implementation::Optimized,
          "duckdb" => queries::Implementation::DuckDb,
          _ => {
            return Err(
              "implementation must be nested-loop, sort-merge, hash-join, optimized, or duckdb".into(),
            );
          }
        };
      }
      "--data-dir" => dir = args.next().ok_or("missing --data-dir value")?.into(),
      "--runs" => {
        let value = args
          .next()
          .ok_or("missing --runs value")?
          .parse::<usize>()?;
        if value == 0 {
          return Err("--runs must be positive".into());
        }
        runs = Some(value);
      }
      "--results-dir" => results_dir = args.next().ok_or("missing --results-dir value")?.into(),
      "--queries" => {
        let value = args.next().ok_or("missing --queries value")?;
        queries = if value == "all" {
          (1..=70).collect()
        } else {
          value
            .split(',')
            .map(str::parse)
            .collect::<std::result::Result<Vec<u8>, _>>()?
        };
        if queries.iter().any(|q| !(1..=70).contains(q)) {
          return Err("query numbers must be in 1..=70".into());
        }
      }
      "--limit" => {
        limit = Some(
          args
            .next()
            .ok_or("missing --limit value")?
            .parse::<usize>()?,
        )
      }
      _ => return Err(format!("unknown argument: {arg}; use --help").into()),
    }
  }
  if runs.is_some() && !matches!(implementation, queries::Implementation::DuckDb) {
    return Err("--runs applies only to --implementation duckdb".into());
  }
  let optimized = matches!(implementation, queries::Implementation::Optimized);
  if optimized && queries.iter().any(|&q| !matches!(q, 24 | 30 | 46 | 61)) {
    return Err("optimized supports Q24, Q30, Q46, and Q61. Use --queries 24,30,46,61".into());
  }
  let supports_compact = optimized || matches!(implementation, queries::Implementation::HashJoin);
  if matches!(implementation, queries::Implementation::DuckDb) {
    return launch_duckdb(
      &dir,
      &results_dir,
      &queries,
      limit,
      runs.unwrap_or(3),
      explain,
    );
  }
  let layout = if !supports_compact {
    InputLayout::Full
  } else {
    InputLayout::Compact
  };
  let input_layout = supports_compact.then_some("compact");
  let mut report = results::Report::new(
    &results_dir,
    &dir,
    &queries,
    limit,
    implementation,
    input_layout,
  )?;
  let outcome = execute(
    &dir,
    &queries,
    limit,
    implementation,
    &mut report,
    explain,
    layout,
  );
  report.finish(outcome.as_ref().err().map(ToString::to_string))?;
  outcome
}

// Keep the shared CLI as a thin adapter; Python owns DuckDB execution/reports.
fn launch_duckdb(
  dir: &std::path::Path,
  results_dir: &std::path::Path,
  queries: &[u8],
  limit: Option<usize>,
  runs: usize,
  explain: bool,
) -> Result<()> {
  let python = std::env::var_os("PYTHON").unwrap_or_else(|| "python3".into());
  let mut command = std::process::Command::new(python);
  command
    .arg(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("benchmark_duckdb.py"))
    .arg("--data-dir")
    .arg(dir)
    .arg("--results-dir")
    .arg(results_dir)
    .arg("--queries")
    .arg(
      queries
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(","),
    )
    .arg("--runs")
    .arg(runs.to_string());
  if let Some(n) = limit {
    command.arg("--limit").arg(n.to_string());
  }
  if explain {
    command.arg("--explain");
  }
  let status = command.status()?;
  if status.success() {
    Ok(())
  } else {
    Err(format!("DuckDB benchmark failed ({status})").into())
  }
}

fn execute(
  dir: &std::path::Path,
  queries: &[u8],
  limit: Option<usize>,
  implementation: queries::Implementation,
  report: &mut results::Report,
  explain: bool,
  layout: InputLayout,
) -> Result<()> {
  if let Some(n) = limit {
    eprintln!("SMOKE RUN: at most {n} rows per table (not full SF1)");
  }
  let optimized = matches!(implementation, queries::Implementation::Optimized);
  println!("query,rows,seconds");
  for &q in queries {
    report.start_query(q)?;
    let start = Instant::now();
    let input = match layout {
      InputLayout::Full => Input::Full(loader::load(dir, limit)?),
      InputLayout::Compact if q == 24 && optimized => {
        Input::CompactQ24(loader::load_compact_q24(dir, limit)?)
      }
      InputLayout::Compact if q == 30 && optimized => {
        Input::CompactQ30(loader::load_compact_q30(dir, limit)?)
      }
      InputLayout::Compact if q == 46 && optimized => {
        Input::CompactQ46(loader::load_compact_q46(dir, limit)?)
      }
      InputLayout::Compact if q == 61 && optimized => {
        Input::CompactQ61(loader::load_compact_q61(dir, limit)?)
      }
      InputLayout::Compact => {
        Input::CompactHashJoin(loader::load_compact_hash_join(dir, q, limit)?)
      }
    };
    let load_seconds = start.elapsed().as_secs_f64();
    eprintln!("q{q} load time: {load_seconds:.3}s");
    eprintln!("running q{q} ({})", implementation.as_str());
    if explain {
      match &input {
        Input::CompactQ46(db) => queries::explain_compact(db),
        _ => (),
      }
    }
    let start = Instant::now();
    let rows = match &input {
      Input::Full(db) => queries::run(db, q, implementation),
      Input::CompactQ24(db) => joblight::optimized::compact::q24::q24_compact(db).len(),
      Input::CompactQ30(db) => joblight::optimized::compact::q30::q30_compact(db).len(),
      Input::CompactQ46(db) => queries::run_compact(db),
      Input::CompactQ61(db) => joblight::optimized::compact::q61::q61_compact(db).len(),
      Input::CompactHashJoin(db) => db.run(q),
    };
    let seconds = start.elapsed().as_secs_f64();
    report.record_query(q, rows, seconds, load_seconds)?;
    println!("q{q},{rows},{seconds:.6}");
  }
  Ok(())
}
