fn compact_table<T>(
  name: &str,
  root: &str,
  decode: impl Fn(&mut std::str::Split<'_, char>) -> Result<T, Box<dyn std::error::Error>>,
) -> Result<Vec<T>, Box<dyn std::error::Error>> {
  table(name, root, |row| {
    let mut fields = row.split('\t');
    let value = decode(&mut fields)?;
    if fields.next().is_some() {
      return Err(format!("Too many columns in {name}.tsv").into());
    }
    Ok(value)
  })
}

fn parse_integer(field: &str) -> Result<i32, Box<dyn std::error::Error>> {
  Ok(field.strip_prefix('i').ok_or("Expected an integer field")?.parse()?)
}

fn int(fields: &mut std::str::Split<'_, char>) -> Result<i32, Box<dyn std::error::Error>> {
  parse_integer(fields.next().ok_or("Missing integer field")?)
}

fn nullable_int(fields: &mut std::str::Split<'_, char>) -> Result<Option<i32>, Box<dyn std::error::Error>> {
  let field = fields.next().ok_or("Missing nullable integer field")?;
  if field == "z" { Ok(None) } else { parse_integer(field).map(Some) }
}
