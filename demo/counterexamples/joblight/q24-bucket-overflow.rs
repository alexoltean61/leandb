use crate::schema::RowCiTMc;

pub struct CastRow {
    pub id: i32,
    pub movie_id: i32,
    pub role_id: i32,
}

pub struct CompactDb {
    pub title_ids: Vec<i32>,
    pub cast_infos: Vec<CastRow>,
    /// Each pair is (movie_id, row id).
    pub movie_companies: Vec<(i32, i32)>,
}

#[derive(Clone, Copy, Default)]
struct Bucket {
    // One-based index into movie_companies; zero marks the end of a chain.
    head: usize,
    title_count: usize,
}

#[inline]
fn company_slot(
    movie_id: i32,
    min_id: i32,
    dense: bool,
    buckets: &Vec<Bucket>,
    companies: &Vec<(i32, i32)>,
) -> usize {
    let len = buckets.len();
    if dense {
        let offset = (movie_id as i64).wrapping_sub(min_id as i64);
        if offset >= 0 && (offset as u64) < len as u64 {
            return offset as usize;
        }
        return len;
    }

    // A nonempty bucket's head identifies its key. The sparse table has
    // at least one empty bucket, so even an unsuccessful probe terminates.
    let hash = (movie_id as u32 as u64).wrapping_mul(0x9E37_79B1_u64) >> 16;
    let mut slot = (hash % len as u64) as usize;
    let mut head = buckets[slot].head;
    while head != 0 && companies[head.wrapping_sub(1)].0 != movie_id {
        slot = slot.wrapping_add(1);
        if slot == len {
            slot = 0;
        }
        head = buckets[slot].head;
    }
    slot
}

pub fn q24_compact(db: &CompactDb) -> Vec<RowCiTMc> {
    let companies = &db.movie_companies;
    let company_len = companies.len();
    let title_len = db.title_ids.len();
    if company_len == 0 || title_len == 0 {
        return Vec::new();
    }

    let cast_len = db.cast_infos.len();
    let mut cast_index = 0usize;
    while cast_index < cast_len && db.cast_infos[cast_index].role_id != 4 {
        cast_index = cast_index.wrapping_add(1);
    }
    if cast_index == cast_len {
        return Vec::new();
    }

    let mut min_id = companies[0].0;
    let mut max_id = min_id;
    let mut company_index = 1usize;
    while company_index < company_len {
        let movie_id = companies[company_index].0;
        if movie_id < min_id {
            min_id = movie_id;
        }
        if movie_id > max_id {
            max_id = movie_id;
        }
        company_index = company_index.wrapping_add(1);
    }

    // The difference of two i32 IDs and the inclusive span fit in i64.
    let span = (max_id as i64).wrapping_sub(min_id as i64).wrapping_add(1) as u64;
    // A valid Vec<(i32, i32)> cannot contain enough elements to wrap this.
    let sparse_len = company_len.wrapping_mul(2);
    let dense = span <= sparse_len as u64;
    let bucket_count = if dense { span as usize } else { sparse_len };

    let mut buckets = Vec::new();
    let mut bucket_index = 0usize;
    while bucket_index < bucket_count {
        buckets.push(Bucket {
            head: 0,
            title_count: 0,
        });
        bucket_index = bucket_index.wrapping_add(1);
    }

    let mut next = Vec::new();
    company_index = 0;
    while company_index < company_len {
        let movie_id = companies[company_index].0;
        let slot = company_slot(movie_id, min_id, dense, &buckets, companies);
        let head = buckets[slot].head;
        let one_based = company_index.wrapping_add(1);
        next.push(head);
        buckets[slot].head = one_based;
        company_index = one_based;
    }

    let mut title_index = 0usize;
    while title_index < title_len {
        let movie_id = db.title_ids[title_index];
        let slot = company_slot(movie_id, min_id, dense, &buckets, companies);
        if slot < bucket_count {
            if buckets[slot].head != 0 {
                let title_count = buckets[slot].title_count;
                buckets[slot].title_count = title_count.wrapping_add(1);
            }
        }
        title_index = title_index.wrapping_add(1);
    }

    let mut result = Vec::new();
    while cast_index < cast_len {
        if db.cast_infos[cast_index].role_id == 4 {
            let ci_id = db.cast_infos[cast_index].id;
            let movie_id = db.cast_infos[cast_index].movie_id;
            let slot = company_slot(movie_id, min_id, dense, &buckets, companies);
            if slot < bucket_count {
                let title_count = buckets[slot].title_count;
                if title_count != 0 {
                    let mut link = buckets[slot].head;
                    while link != 0 {
                        let i = link.wrapping_sub(1);
                        let mc_id = companies[i].1;
                        let mut emitted = 0usize;
                        while emitted < title_count {
                            result.push(RowCiTMc {
                                ci_id,
                                t_id: movie_id,
                                mc_id,
                            });
                            emitted = emitted.wrapping_add(1);
                        }
                        link = next[i];
                    }
                }
            }
        }
        cast_index = cast_index.wrapping_add(1);
    }

    result
}
