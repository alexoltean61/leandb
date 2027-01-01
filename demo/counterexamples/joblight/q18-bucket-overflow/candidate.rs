use crate::{Cell, Db};

struct KeywordRow {
  movie_id: i64,
  row_index: usize,
  next: usize,
}

struct Bucket {
  movie_id: i64,
  head: usize,
  title_count: usize,
}

#[inline]
fn find_bucket(buckets: &Vec<Bucket>, movie_id: i64) -> usize {
  let mask = buckets.len().wrapping_sub(1);
  let product = (movie_id as u64 as u128).wrapping_mul(11_400_714_819_323_198_485_u128);
  let mut slot = ((product >> 32) as usize) & mask;

  while buckets[slot].head != 0 && buckets[slot].movie_id != movie_id {
    slot = slot.wrapping_add(1) & mask;
  }
  slot
}

fn copy_cell(cell: &Cell) -> Cell {
  match cell {
    Cell::Null => Cell::Null,
    Cell::Int(value) => Cell::Int(*value),
    Cell::Decimal(value, scale) => Cell::Decimal(*value, *scale),
    Cell::Date(value) => Cell::Date(*value),
    Cell::Text(bytes) => {
      let mut copied = Vec::new();
      let mut i = 0_usize;
      while i < bytes.len() {
        copied.push(bytes[i]);
        i = i.wrapping_add(1);
      }
      Cell::Text(copied)
    }
  }
}

fn emit_cast_rows(
  result: &mut Vec<Vec<Cell>>,
  keyword_table: &Vec<Vec<Cell>>,
  keywords: &Vec<KeywordRow>,
  bucket: &Bucket,
  cast_id: &Cell,
) {
  let mut title = 0_usize;
  let mut link = bucket.head;
  while title < bucket.title_count {
    let position = link.wrapping_sub(1);
    let keyword_row = keywords[position].row_index;

    let mut row = Vec::new();
    row.push(copy_cell(&keyword_table[keyword_row][0]));
    row.push(Cell::Int(bucket.movie_id));
    row.push(copy_cell(cast_id));
    result.push(row);

    link = keywords[position].next;
    if link == 0 {
      title = title.wrapping_add(1);
      link = bucket.head;
    }
  }
}

pub fn query(db: &Db) -> Vec<Vec<Cell>> {
  let mut keywords = Vec::new();
  let mut i = 0_usize;
  while i < db.movie_keyword.len() {
    let row = &db.movie_keyword[i];
    if let Cell::Int(8200) = row[2] {
      if let Cell::Int(movie_id) = row[1] {
        keywords.push(KeywordRow {
          movie_id,
          row_index: i,
          next: 0,
        });
      }
    }
    i = i.wrapping_add(1);
  }
  if keywords.len() == 0 {
    return Vec::new();
  }

  let mut bucket_count = 1_usize;
  while bucket_count / 2 < keywords.len() {
    bucket_count = bucket_count.wrapping_mul(2);
  }

  let mut buckets = Vec::new();
  let mut b = 0_usize;
  while b < bucket_count {
    buckets.push(Bucket {
      movie_id: 0,
      head: 0,
      title_count: 0,
    });
    b = b.wrapping_add(1);
  }

  // Links are one-based; zero marks an empty bucket or the end of a chain.
  // Insert in reverse so each chain follows the source row order.
  let mut k = keywords.len();
  while k > 0 {
    k = k.wrapping_sub(1);
    let movie_id = keywords[k].movie_id;
    let slot = find_bucket(&buckets, movie_id);
    keywords[k].next = buckets[slot].head;
    buckets[slot] = Bucket {
      movie_id,
      head: k.wrapping_add(1),
      title_count: 0,
    };
  }

  let mut any_title = false;
  let mut t = 0_usize;
  while t < db.title.len() {
    let row = &db.title[t];
    if let Cell::Int(year) = row[2] {
      if year > 2000 {
        if let Cell::Int(movie_id) = row[0] {
          let slot = find_bucket(&buckets, movie_id);
          if buckets[slot].head != 0 {
            let count = buckets[slot].title_count;
            buckets[slot].title_count = count.wrapping_add(1);
            any_title = true;
          }
        }
      }
    }
    t = t.wrapping_add(1);
  }
  if !any_title {
    return Vec::new();
  }

  let mut result = Vec::new();
  let mut c = 0_usize;
  while c < db.cast_info.len() {
    let row = &db.cast_info[c];
    if let Cell::Int(movie_id) = row[2] {
      let slot = find_bucket(&buckets, movie_id);
      let bucket = &buckets[slot];
      if bucket.title_count != 0 {
        emit_cast_rows(&mut result, &db.movie_keyword, &keywords, bucket, &row[0]);
      }
    }
    c = c.wrapping_add(1);
  }
  result
}
