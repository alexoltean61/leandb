use crate::Result;
use joblight::schema::*;
use std::path::Path;

#[path = "loader/catalog.rs"]
mod catalog;
pub use catalog::{
  load_compact_hash_join, load_compact_q24, load_compact_q30, load_compact_q46, load_compact_q61,
};

const PRODUCTION_YEAR_COLUMN: usize = 4;

// JOB CSV: no header, comma delimiter, double-quote quoting, backslash escaping.
fn read_table<T>(
  dir: &Path,
  name: &str,
  width: usize,
  limit: Option<usize>,
  mut parse: impl FnMut(&csv::StringRecord) -> Result<T>,
) -> Result<Vec<T>> {
  let path = dir.join(format!("{name}.csv"));
  let mut reader = csv::ReaderBuilder::new()
    .has_headers(false)
    .double_quote(false)
    .escape(Some(b'\\'))
    .from_path(&path)
    .map_err(|error| format!("cannot open IMDb CSV {}: {error}", path.display()))?;
  let mut rows = Vec::new();
  for (i, record) in reader
    .records()
    .take(limit.unwrap_or(usize::MAX))
    .enumerate()
  {
    let context = || format!("{} record {}", path.display(), i + 1);
    let record = record.map_err(|e| format!("{}: {e}", context()))?;
    if record.len() != width {
      return Err(
        format!(
          "{}: expected {width} fields, got {}",
          context(),
          record.len()
        )
        .into(),
      );
    }
    if name == "title" && record[PRODUCTION_YEAR_COLUMN].is_empty() {
      continue;
    }
    let row = parse(&record).map_err(|e| format!("{}: {e}", context()))?;
    rows.push(row);
  }
  eprintln!("loaded {name}: {} rows", rows.len());
  Ok(rows)
}

fn integer(r: &csv::StringRecord, i: usize) -> Result<i32> {
  r[i]
    .parse()
    .map_err(|e| format!("column {}: {e}", i + 1).into())
}

fn optional_integer(r: &csv::StringRecord, i: usize, default: i32) -> Result<i32> {
  if r[i].is_empty() {
    Ok(default)
  } else {
    integer(r, i)
  }
}

pub fn load(dir: &Path, limit: Option<usize>) -> Result<Db> {
  Ok(Db {
    titles: read_table(dir, "title", 12, limit, |r| {
      Ok(Title {
        id: integer(r, 0)?,
        title: r[1].to_owned(),
        imdb_index: r[2].to_owned(),
        kind_id: integer(r, 3)?,
        production_year: integer(r, PRODUCTION_YEAR_COLUMN)?,
        imdb_id: optional_integer(r, 5, 0)?,
        phonetic_code: r[6].to_owned(),
        episode_of_id: optional_integer(r, 7, 0)?,
        season_nr: optional_integer(r, 8, 0)?,
        episode_nr: optional_integer(r, 9, 0)?,
        series_years: r[10].to_owned(),
        md5sum: r[11].to_owned(),
      })
    })?,
    cast_infos: read_table(dir, "cast_info", 7, limit, |r| {
      Ok(CastInfo {
        id: integer(r, 0)?,
        person_id: integer(r, 1)?,
        movie_id: integer(r, 2)?,
        person_role_id: optional_integer(r, 3, 0)?,
        note: r[4].to_owned(),
        nr_order: optional_integer(r, 5, 0)?,
        role_id: integer(r, 6)?,
      })
    })?,
    movie_companies: read_table(dir, "movie_companies", 5, limit, |r| {
      Ok(MovieCompanies {
        id: integer(r, 0)?,
        movie_id: integer(r, 1)?,
        company_id: integer(r, 2)?,
        company_type_id: integer(r, 3)?,
        note: r[4].to_owned(),
      })
    })?,
    movie_infos: read_table(dir, "movie_info", 5, limit, |r| {
      Ok(MovieInfo {
        id: integer(r, 0)?,
        movie_id: integer(r, 1)?,
        info_type_id: integer(r, 2)?,
        info: r[3].to_owned(),
        note: r[4].to_owned(),
      })
    })?,
    movie_info_idxs: read_table(dir, "movie_info_idx", 5, limit, |r| {
      Ok(MovieInfoIdx {
        id: integer(r, 0)?,
        movie_id: integer(r, 1)?,
        info_type_id: integer(r, 2)?,
        info: r[3].to_owned(),
        note: r[4].to_owned(),
      })
    })?,
    movie_keywords: read_table(dir, "movie_keyword", 3, limit, |r| {
      Ok(MovieKeyword {
        id: integer(r, 0)?,
        movie_id: integer(r, 1)?,
        keyword_id: integer(r, 2)?,
      })
    })?,
  })
}
