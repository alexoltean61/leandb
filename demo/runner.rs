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

fn measure<T>(run: impl Fn() -> T) -> Result<(), Box<dyn std::error::Error>> {
  let _ = std::hint::black_box(run());
  let mut timings = Vec::new();
  for _ in 0..5 {
    let started = Instant::now();
    let rows = std::hint::black_box(run());
    timings.push(started.elapsed().as_nanos().max(1));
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
