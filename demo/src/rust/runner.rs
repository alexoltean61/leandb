use std::io::{BufRead, Write};
use std::time::Instant;

fn table(name: &str, root: &str) -> Result<Vec<Vec<Cell>>, Box<dyn std::error::Error>> {
  let file = std::fs::File::open(format!("{root}/{name}.tsv"))?;
  let mut rows = Vec::new();
  for row in std::io::BufReader::new(file).lines() {
    let row = row?;
    let mut cells = Vec::new();
    for field in row.split('\t') {
      let (kind, value) = field.split_at(1);
      let cell = match kind {
        "z" => Cell::Null,
        "i" => Cell::Int(value.parse()?),
        "n" => {
          let (number, scale) = value.split_once(':').ok_or("invalid decimal")?;
          Cell::Decimal(number.parse()?, scale.parse()?)
        }
        "s" => Cell::Text((0..value.len()).step_by(2)
          .map(|i| u8::from_str_radix(&value[i..i + 2], 16))
          .collect::<Result<Vec<_>, _>>()?),
        "d" => Cell::Date(value.parse()?),
        _ => return Err("unknown input type".into()),
      };
      cells.push(cell);
    }
    rows.push(cells);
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

fn write_projected_rows(path: &str, rows: Vec<Vec<Cell>>) -> Result<(), Box<dyn std::error::Error>> {
  let mut output = std::io::BufWriter::new(std::fs::File::create(path)?);
  for row in rows {
    for (index, cell) in row.into_iter().enumerate() {
      if index > 0 {
        write!(output, "\t")?;
      }
      match cell {
        Cell::Int(id) => write!(output, "{id}")?,
        Cell::Null => write!(output, "z")?,
        _ => return Err("projected results must contain integer IDs or NULL".into()),
      }
    }
    writeln!(output)?;
  }
  output.flush()?;
  Ok(())
}
