//! Q30 filters titles before grouping companies and probing with cast rows.

use crate::schema::{Db, RowTCiMc};
use crate::tuned::index::{KeyIndex, filled};
use crate::tuned::join::{GroupColumn, group_column};

const YEAR_GT: i32 = 1990;
const DENSE_KEY_LIMIT: i32 = 4_194_304;

pub struct TitleRow {
    pub id: i32,
    pub production_year: i32,
}

pub struct CompactDb {
    pub titles: Vec<TitleRow>,
    /// Each pair is (movie_id, row id).
    pub cast_infos: Vec<(i32, i32)>,
    /// Each pair is (movie_id, row id).
    pub movie_companies: Vec<(i32, i32)>,
}

#[derive(Clone, Copy)]
struct CompanyRange {
    start: u32,
    end: u32,
}

struct DenseTitleIndex {
    ranges: Vec<CompanyRange>,
    companies: Vec<i32>,
}

impl DenseTitleIndex {
    /// Use one directly indexed company range per movie when eligible titles
    /// have unique, bounded nonnegative keys. Otherwise use the general plan.
    fn new(titles: &[(i32, i32)], companies: &[(i32, i32)]) -> Option<Self> {
        if companies.len() >= u32::MAX as usize {
            return None;
        }
        let mut largest = 0;
        for &(key, _) in titles {
            if !(0..DENSE_KEY_LIMIT).contains(&key) {
                return None;
            }
            largest = largest.max(key);
        }

        let mut positions = vec![0u32; largest as usize + 1];
        for &(key, _) in titles {
            let position = &mut positions[key as usize];
            if *position != 0 {
                return None;
            }
            *position = 1;
        }
        for &(key, _) in companies {
            if let Some(position) = positions.get_mut(key as usize) {
                if *position != 0 {
                    *position += 1;
                }
            }
        }

        // For an eligible key, the count is biased by one. Reuse the buffer
        // for the biased scatter cursor, with zero reserved for empty groups.
        let mut end = 0;
        let mut ranges = Vec::with_capacity(positions.len());
        for position in &mut positions {
            let start = end;
            if *position > 1 {
                end += *position - 1;
                *position = start + 1;
            } else {
                *position = 0;
            }
            ranges.push(CompanyRange { start, end });
        }
        let mut payloads = vec![0; end as usize];
        for &(key, id) in companies {
            if let Some(position) = positions.get_mut(key as usize) {
                if *position != 0 {
                    payloads[(*position - 1) as usize] = id;
                    *position += 1;
                }
            }
        }
        Some(Self {
            ranges,
            companies: payloads,
        })
    }

    fn execute(&self, cast_infos: &[(i32, i32)]) -> Vec<RowTCiMc> {
        let mut output = Vec::new();
        for &(movie_id, cast_id) in cast_infos {
            if let Some(range) = self.ranges.get(movie_id as usize) {
                for &company_id in &self.companies[range.start as usize..range.end as usize] {
                    output.push(RowTCiMc {
                        t_id: movie_id,
                        ci_id: cast_id,
                        mc_id: company_id,
                    });
                }
            }
        }
        output
    }
}

struct TitleIndex {
    keys: KeyIndex,
    title_counts: Vec<usize>,
    companies: GroupColumn,
}

impl TitleIndex {
    fn new(titles: &Vec<(i32, i32)>, companies: &Vec<(i32, i32)>) -> Self {
        let keys = KeyIndex::new(titles);
        let groups = keys.len();
        let mut title_counts = filled(groups, 0);
        let mut group_ids = Vec::new();
        for group in 0..groups {
            group_ids.push(group + 1);
        }
        for i in 0..titles.len() {
            if let Some(group) = keys.lookup(titles[i].0) {
                title_counts[group] += 1;
            }
        }
        let companies = group_column(companies, &keys, &group_ids, groups);
        Self {
            keys,
            title_counts,
            companies,
        }
    }

    #[inline]
    fn emit(&self, movie_id: i32, cast_id: i32, output: &mut Vec<RowTCiMc>) {
        if let Some(group) = self.keys.lookup(movie_id) {
            let start = self.companies.offsets[group];
            let end = self.companies.offsets[group + 1];
            for _ in 0..self.title_counts[group] {
                for position in start..end {
                    output.push(RowTCiMc {
                        t_id: movie_id,
                        ci_id: cast_id,
                        mc_id: self.companies.values[position],
                    });
                }
            }
        }
    }
}

pub fn q30_compact(db: &CompactDb) -> Vec<RowTCiMc> {
    let mut titles = Vec::new();
    for i in 0..db.titles.len() {
        let title = &db.titles[i];
        if title.production_year > YEAR_GT {
            titles.push((title.id, title.id));
        }
    }
    if titles.len() == 0 || db.movie_companies.len() == 0 {
        return Vec::new();
    }

    if let Some(index) = DenseTitleIndex::new(&titles, &db.movie_companies) {
        return index.execute(&db.cast_infos);
    }
    let index = TitleIndex::new(&titles, &db.movie_companies);
    let mut output = Vec::new();
    for i in 0..db.cast_infos.len() {
        let (movie_id, cast_id) = db.cast_infos[i];
        index.emit(movie_id, cast_id, &mut output);
    }
    output
}

pub fn q30(db: &Db) -> Vec<RowTCiMc> {
    let mut titles = Vec::new();
    for i in 0..db.titles.len() {
        let title = &db.titles[i];
        if title.production_year > YEAR_GT {
            titles.push((title.id, title.id));
        }
    }
    if titles.len() == 0 || db.movie_companies.len() == 0 {
        return Vec::new();
    }

    let mut companies = Vec::new();
    for i in 0..db.movie_companies.len() {
        let company = &db.movie_companies[i];
        companies.push((company.movie_id, company.id));
    }
    let index = TitleIndex::new(&titles, &companies);
    let mut output = Vec::new();
    for i in 0..db.cast_infos.len() {
        let cast = &db.cast_infos[i];
        index.emit(cast.movie_id, cast.id, &mut output);
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_ranges_preserve_company_order_and_exclude_unmatched_movies() {
        let titles = vec![(1, 1), (4, 4), (5, 5)];
        let companies = vec![(1, 10), (2, 20), (4, 40), (-1, 30), (1, 11), (1, 10)];
        let index = DenseTitleIndex::new(&titles, &companies).unwrap();
        let rows: Vec<_> = index
            .execute(&[(5, 1), (4, 2), (-1, 3), (1, 4), (2, 5), (9, 6)])
            .into_iter()
            .map(|row| (row.t_id, row.ci_id, row.mc_id))
            .collect();
        assert_eq!(rows, [(4, 2, 40), (1, 4, 10), (1, 4, 11), (1, 4, 10)]);
        assert!(DenseTitleIndex::new(&[(1, 1), (1, 1)], &companies).is_none());
    }

    #[test]
    fn compact_join_preserves_multiplicity_and_applies_the_strict_year_filter() {
        let db = CompactDb {
            titles: vec![
                TitleRow {
                    id: -1,
                    production_year: 1991,
                },
                TitleRow {
                    id: -1,
                    production_year: 2000,
                },
                TitleRow {
                    id: -1,
                    production_year: 1990,
                },
                TitleRow {
                    id: 3,
                    production_year: 1990,
                },
                TitleRow {
                    id: 5,
                    production_year: 2001,
                },
            ],
            cast_infos: vec![(-1, 7), (-1, 8), (3, 9), (5, 10), (21, 11)],
            movie_companies: vec![(-1, 10), (-1, 11), (3, 12), (21, 13)],
        };
        let rows: Vec<_> = q30_compact(&db)
            .into_iter()
            .map(|row| (row.t_id, row.ci_id, row.mc_id))
            .collect();
        assert_eq!(
            rows,
            [
                (-1, 7, 10),
                (-1, 7, 11),
                (-1, 7, 10),
                (-1, 7, 11),
                (-1, 8, 10),
                (-1, 8, 11),
                (-1, 8, 10),
                (-1, 8, 11),
            ]
        );
    }
}
