use crate::Cell;

struct Movie {
  id: i64,
  keyword_head: usize,
  title_count: usize,
}

struct Keyword {
  row: usize,
  next: usize,
}

// Zero marks an empty slot; occupied slots store a movie index plus one.
fn find_slot(slots: &[usize], movies: &[Movie], id: i64) -> usize {
  let mask = slots.len().wrapping_sub(1);
  let hash = (id as u64).wrapping_mul(0x9e3779b97f4a7c15);
  let mut slot = ((hash ^ (hash >> 32)) as usize) & mask;
  loop {
    let entry = slots[slot];
    if entry == 0 {
      return slot;
    }
    if movies[entry.wrapping_sub(1)].id == id {
      return slot;
    }
    slot = slot.wrapping_add(1) & mask;
  }
}

pub fn query(db: &crate::Db) -> Vec<Vec<crate::Cell>> {
  let mut result = Vec::new();
  let mut keywords = Vec::new();

  let mut i = 0usize;
  while i < db.movie_keyword.len() {
    let row = &db.movie_keyword[i];
    if let Cell::Int(8200) = row[2] {
      if let Cell::Int(_) = row[1] {
        keywords.push(Keyword { row: i, next: 0 });
      }
    }
    i = i.wrapping_add(1);
  }
  if keywords.len() == 0 {
    return result;
  }

  let mut capacity = 2usize;
  while capacity / 2 < keywords.len() {
    capacity = capacity.wrapping_mul(2);
  }
  let mut slots = Vec::new();
  while slots.len() < capacity {
    slots.push(0usize);
  }
  let mut movies = Vec::new();

  i = 0;
  while i < keywords.len() {
    let row = keywords[i].row;
    if let Cell::Int(id) = db.movie_keyword[row][1] {
      let slot = find_slot(&slots, &movies, id);
      let entry = slots[slot];
      let link = i.wrapping_add(1);
      if entry == 0 {
        movies.push(Movie {
          id,
          keyword_head: link,
          title_count: 0,
        });
        slots[slot] = movies.len();
      } else {
        let movie_index = entry.wrapping_sub(1);
        keywords[i].next = movies[movie_index].keyword_head;
        movies[movie_index].keyword_head = link;
      }
    }
    i = i.wrapping_add(1);
  }

  let mut has_match = false;
  i = 0;
  while i < db.title.len() {
    let row = &db.title[i];
    if let Cell::Int(year) = row[1] {
      if year > 2000 {
        if let Cell::Int(id) = row[0] {
          let entry = slots[find_slot(&slots, &movies, id)];
          if entry != 0 {
            let movie = &mut movies[entry.wrapping_sub(1)];
            movie.title_count = movie.title_count.wrapping_add(1);
            has_match = true;
          }
        }
      }
    }
    i = i.wrapping_add(1);
  }
  if !has_match {
    return result;
  }

  i = 0;
  while i < db.cast_info.len() {
    let row = &db.cast_info[i];
    if let Cell::Int(id) = row[1] {
      let entry = slots[find_slot(&slots, &movies, id)];
      if entry != 0 {
        let movie = &movies[entry.wrapping_sub(1)];
        if movie.title_count != 0 {
          let mut link = movie.keyword_head;
          while link != 0 {
            let keyword = &keywords[link.wrapping_sub(1)];
            let keyword_id = &db.movie_keyword[keyword.row][0];
            let mut n = 0usize;
            while n < movie.title_count {
              let mut output = Vec::new();
              output.push(keyword_id.clone());
              output.push(Cell::Int(id));
              output.push(row[0].clone());
              result.push(output);
              n = n.wrapping_add(1);
            }
            link = keyword.next;
          }
        }
      }
    }
    i = i.wrapping_add(1);
  }

  result
}
