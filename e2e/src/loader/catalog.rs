use super::{PRODUCTION_YEAR_COLUMN, integer, read_table};
use crate::Result;
use joblight::optimized::compact::q24::{CastRow, CompactDb};
use joblight::optimized::compact::{q30, q46, q61};
use joblight_compact_hash_join::{Input, Source};
use std::{error::Error, path::Path};

struct CsvInput<'a> {
  dir: &'a Path,
  limit: Option<usize>,
}

impl Source for CsvInput<'_> {
  type Error = Box<dyn Error>;

  fn read<T, const N: usize>(
    &mut self,
    table: &str,
    columns: [&str; N],
    row: impl Fn([i32; N]) -> T,
  ) -> Result<Vec<T>> {
    // Physical CSV positions. The generated input type selects the columns.
    let (width, fields): (usize, &[(&str, usize)]) = match table {
      "title" => (
        12,
        &[
          ("id", 0),
          ("kind_id", 3),
          ("production_year", PRODUCTION_YEAR_COLUMN),
        ],
      ),
      "cast_info" => (7, &[("id", 0), ("movie_id", 2), ("role_id", 6)]),
      "movie_companies" => (
        5,
        &[
          ("id", 0),
          ("movie_id", 1),
          ("company_id", 2),
          ("company_type_id", 3),
        ],
      ),
      "movie_info" | "movie_info_idx" => (5, &[("id", 0), ("movie_id", 1), ("info_type_id", 2)]),
      "movie_keyword" => (3, &[("id", 0), ("movie_id", 1), ("keyword_id", 2)]),
      _ => return Err(format!("unknown JOB-light table: {table}").into()),
    };
    let mut selected = [0; N];
    for (selection, name) in selected.iter_mut().zip(columns) {
      let (_, index) = fields
        .iter()
        .find(|&&(field, _)| field == name)
        .ok_or_else(|| format!("unsupported projected column {table}.{name}"))?;
      *selection = *index;
    }
    read_table(self.dir, table, width, self.limit, |record| {
      let mut values = [0; N];
      for (value, index) in values.iter_mut().zip(selected) {
        *value = integer(record, index)?;
      }
      Ok(row(values))
    })
  }
}

pub fn load_compact_hash_join(dir: &Path, query: u8, limit: Option<usize>) -> Result<Input> {
  Input::load(query, &mut CsvInput { dir, limit })
}

pub fn load_compact_q24(dir: &Path, limit: Option<usize>) -> Result<CompactDb> {
  let mut input = CsvInput { dir, limit };
  Ok(CompactDb {
    title_ids: input.read("title", ["id"], |[id]| id)?,
    cast_infos: input.read(
      "cast_info",
      ["id", "movie_id", "role_id"],
      |[id, movie_id, role_id]| CastRow {
        id,
        movie_id,
        role_id,
      },
    )?,
    movie_companies: input.read("movie_companies", ["movie_id", "id"], |[movie_id, id]| {
      (movie_id, id)
    })?,
  })
}

pub fn load_compact_q30(dir: &Path, limit: Option<usize>) -> Result<q30::CompactDb> {
  let mut input = CsvInput { dir, limit };
  Ok(q30::CompactDb {
    titles: input.read(
      "title",
      ["id", "production_year"],
      |[id, production_year]| q30::TitleRow {
        id,
        production_year,
      },
    )?,
    cast_infos: input.read("cast_info", ["movie_id", "id"], |[movie_id, id]| {
      (movie_id, id)
    })?,
    movie_companies: input.read("movie_companies", ["movie_id", "id"], |[movie_id, id]| {
      (movie_id, id)
    })?,
  })
}

pub fn load_compact_q46(dir: &Path, limit: Option<usize>) -> Result<q46::CompactDb> {
  let mut input = CsvInput { dir, limit };
  let movie_info = |[id, movie_id, info_type_id]: [i32; 3]| q46::MovieInfo {
    id,
    movie_id,
    info_type_id,
  };
  Ok(q46::CompactDb {
    titles: input.read("title", ["id", "production_year"], |[id, production_year]| {
      q46::Title { id, production_year }
    })?,
    movie_infos: input.read("movie_info", ["id", "movie_id", "info_type_id"], movie_info)?,
    movie_info_idxs: input.read("movie_info_idx", ["id", "movie_id", "info_type_id"], movie_info)?,
    cast_infos: input.read("cast_info", ["id", "movie_id"], |[id, movie_id]| {
      q46::CastInfo { id, movie_id }
    })?,
  })
}

pub fn load_compact_q61(dir: &Path, limit: Option<usize>) -> Result<q61::CompactDb> {
  let mut input = CsvInput { dir, limit };
  let movie_info = |[movie_id, id, info_type_id]: [i32; 3]| q61::MovieInfo {
    movie_id,
    id,
    info_type_id,
  };
  Ok(q61::CompactDb {
    title_ids: input.read("title", ["id"], |[id]| id)?,
    movie_infos: input.read("movie_info", ["movie_id", "id", "info_type_id"], movie_info)?,
    movie_info_idxs: input.read("movie_info_idx", ["movie_id", "id", "info_type_id"], movie_info)?,
    cast_infos: input.read("cast_info", ["movie_id", "id"], |[movie_id, id]| {
      (movie_id, id)
    })?,
    movie_keywords: input.read("movie_keyword", ["movie_id", "id"], |[movie_id, id]| {
      (movie_id, id)
    })?,
  })
}
