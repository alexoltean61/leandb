use std::io::{BufRead, Write};
use std::time::Instant;

fn table<T>(
  name: &str,
  root: &str,
  read_row: impl Fn(&str) -> Result<T, Box<dyn std::error::Error>>,
) -> Result<Vec<T>, Box<dyn std::error::Error>> {
  let file = std::fs::File::open(format!("{root}/{name}.tsv"))?;
  let mut rows = Vec::new();
  for row in std::io::BufReader::new(file).lines() {
    rows.push(read_row(&row?)?);
  }
  Ok(rows)
}

fn measure<T>(progress: bool, run: impl Fn() -> Vec<T>) -> Result<(), Box<dyn std::error::Error>> {
  if progress {
    eprintln!("Benchmark: Warming up Rust");
  }
  let started = Instant::now();
  let warmup = std::hint::black_box(run());
  let elapsed = started.elapsed().as_nanos().max(1);
  let row_count = warmup.len();
  if progress {
    eprintln!("Benchmark: Warm-up completed in {elapsed} ns. Warm-up returned {row_count} rows");
  }
  drop(warmup);
  let mut timings = Vec::new();
  for sample in 1..=5 {
    if progress {
      eprintln!("Benchmark: Measuring run {sample} of 5. Warm-up returned {row_count} rows");
    }
    let started = Instant::now();
    let rows = std::hint::black_box(run());
    let elapsed = started.elapsed().as_nanos().max(1);
    timings.push(elapsed);
    if progress {
      eprintln!("Benchmark: Completed run {sample} in {elapsed} ns");
    }
    drop(rows);
  }
  println!("{timings:?}");
  Ok(())
}
