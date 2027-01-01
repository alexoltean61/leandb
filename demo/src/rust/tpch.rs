fn read_tpch_row(row: &str) -> Result<Vec<Cell>, Box<dyn std::error::Error>> {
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
  Ok(cells)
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
