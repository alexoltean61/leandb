use crate::{Cell, Db};

struct KeywordRow {
  movie_id: i64,
  row_index: usize,
  next: usize,
}

struct MovieSlot {
  movie_id: i64,
  head: usize,
  title_count: usize,
}

#[inline]
fn increment(mut value: usize) -> usize {
  let mut bit = 1usize;
  while (value & bit) != 0 {
    value ^= bit;
    bit <<= 1;
  }
  value ^ bit
}

// All callers pass a nonzero index or capacity.
#[inline]
fn decrement_nonzero(mut value: usize) -> usize {
  let mut bit = 1usize;
  while (value & bit) == 0 {
    value ^= bit;
    bit <<= 1;
  }
  value ^ bit
}

#[inline]
fn find_slot(slots: &Vec<MovieSlot>, mask: usize, movie_id: i64) -> usize {
  let key = movie_id as u64;
  let mixed = key ^ (key >> 17) ^ (key >> 35) ^ (key >> 51);
  let mut slot = (mixed as usize) & mask;
  while slots[slot].head != 0 && slots[slot].movie_id != movie_id {
    slot = increment(slot) & mask;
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
      let mut copy = Vec::new();
      let mut i = 0;
      while i < bytes.len() {
        copy.push(bytes[i]);
        i = increment(i);
      }
      Cell::Text(copy)
    }
  }
}

pub fn query(db: &Db) -> Vec<Vec<Cell>> {
  let mut keywords = Vec::new();
  let mut row = 0;
  while row < db.movie_keyword.len() {
    if let Cell::Int(8200) = &db.movie_keyword[row][2] {
      if let Cell::Int(movie_id) = &db.movie_keyword[row][1] {
        keywords.push(KeywordRow {
          movie_id: *movie_id,
          row_index: row,
          next: 0,
        });
      }
    }
    row = increment(row);
  }

  let count = keywords.len();
  if count == 0 {
    return Vec::new();
  }

  // KeywordRow is larger than one byte, so twice its vector length fits.
  let target = count << 1;
  let mut capacity = 1usize;
  while capacity < target {
    capacity <<= 1;
  }
  let mask = decrement_nonzero(capacity);
  let mut slots = Vec::new();
  let mut i = 0;
  while i < capacity {
    slots.push(MovieSlot {
      movie_id: 0,
      head: 0,
      title_count: 0,
    });
    i = increment(i);
  }

  // A link is the one-based position of a keyword row. Zero ends a chain.
  // Insert backward so each chain follows the original keyword row order.
  let mut link = count;
  while link != 0 {
    let keyword_index = decrement_nonzero(link);
    let movie_id = keywords[keyword_index].movie_id;
    let slot = find_slot(&slots, mask, movie_id);
    let previous_head = slots[slot].head;
    keywords[keyword_index].next = previous_head;
    slots[slot].movie_id = movie_id;
    slots[slot].head = link;
    link = keyword_index;
  }

  let mut have_title = false;
  row = 0;
  while row < db.title.len() {
    if let Cell::Int(year) = &db.title[row][1] {
      if *year > 2000 {
        if let Cell::Int(movie_id) = &db.title[row][0] {
          let slot = find_slot(&slots, mask, *movie_id);
          if slots[slot].head != 0 {
            let title_count = slots[slot].title_count;
            slots[slot].title_count = increment(title_count);
            have_title = true;
          }
        }
      }
    }
    row = increment(row);
  }

  let mut result = Vec::new();
  if !have_title {
    return result;
  }

  row = 0;
  while row < db.cast_info.len() {
    if let Cell::Int(movie_id) = &db.cast_info[row][1] {
      let movie_id = *movie_id;
      let slot = find_slot(&slots, mask, movie_id);
      let title_count = slots[slot].title_count;
      if title_count != 0 {
        let mut link = slots[slot].head;
        while link != 0 {
          let keyword_index = decrement_nonzero(link);
          let keyword_row = keywords[keyword_index].row_index;
          let mut title = 0;
          while title < title_count {
            let mut output = Vec::new();
            output.push(copy_cell(&db.movie_keyword[keyword_row][0]));
            output.push(Cell::Int(movie_id));
            output.push(copy_cell(&db.cast_info[row][0]));
            result.push(output);
            title = increment(title);
          }
          link = keywords[keyword_index].next;
        }
      }
    }
    row = increment(row);
  }

  result
}
