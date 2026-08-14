//! Compact input and direct-address execution for Q30.

use crate::schema::RowTCiMc;
use super::super::q30::{TitleIndex, YEAR_GT};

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

fn dense_size(titles: &Vec<(i32, i32)>) -> Option<usize> {
    let mut largest = 0;
    for i in 0..titles.len() {
        let key = titles[i].0;
        if key < 0 || key >= DENSE_KEY_LIMIT {
            return None;
        }
        if key > largest {
            largest = key;
        }
    }
    let size = largest as usize + 1;
    Some(size)
}

fn mark_titles(titles: &Vec<(i32, i32)>, positions: &mut Vec<u32>) -> bool {
    for i in 0..titles.len() {
        let key = titles[i].0 as usize;
        if positions[key] != 0 {
            return false;
        }
        positions[key] = 1;
    }
    true
}

impl DenseTitleIndex {
    /// Use one directly indexed company range per movie when eligible titles
    /// have unique, bounded nonnegative keys. Otherwise use the general plan.
    fn new(titles: &Vec<(i32, i32)>, companies: &Vec<(i32, i32)>) -> Option<Self> {
        if companies.len() >= u32::MAX as usize {
            return None;
        }
        let Some(size) = dense_size(titles) else {
            return None;
        };
        let mut positions = Vec::with_capacity(size);
        for _ in 0..size {
            positions.push(0);
        }
        if !mark_titles(titles, &mut positions) {
            return None;
        }
        for i in 0..companies.len() {
            let key = companies[i].0 as usize;
            if key < positions.len() {
                let position = positions[key];
                if position != 0 {
                    let next = position + 1;
                    positions[key] = next;
                }
            }
        }

        // Reuse the biased counts as scatter cursors. Zero denotes an empty group.
        let mut end = 0;
        let mut ranges = Vec::with_capacity(positions.len());
        for key in 0..positions.len() {
            let start = end;
            let count = positions[key];
            if count > 1 {
                end += count - 1;
                let cursor = start + 1;
                positions[key] = cursor;
            } else {
                positions[key] = 0;
            }
            ranges.push(CompanyRange { start, end });
        }
        let mut payloads = Vec::with_capacity(end as usize);
        for _ in 0..end as usize {
            payloads.push(0);
        }
        for i in 0..companies.len() {
            let (movie, id) = companies[i];
            let key = movie as usize;
            if key < positions.len() {
                let position = positions[key];
                if position != 0 {
                    payloads[(position - 1) as usize] = id;
                    let next = position + 1;
                    positions[key] = next;
                }
            }
        }
        Some(Self {
            ranges,
            companies: payloads,
        })
    }

    fn execute(&self, cast_infos: &Vec<(i32, i32)>) -> Vec<RowTCiMc> {
        let mut output = Vec::new();
        for i in 0..cast_infos.len() {
            let (movie_id, cast_id) = cast_infos[i];
            let key = movie_id as usize;
            if key < self.ranges.len() {
                let range = &self.ranges[key];
                let start = range.start as usize;
                let end = range.end as usize;
                for position in start..end {
                    let company_id = self.companies[position];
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_ranges_preserve_company_order_and_exclude_unmatched_movies() {
        let titles = vec![(1, 1), (4, 4), (5, 5)];
        let companies = vec![(1, 10), (2, 20), (4, 40), (-1, 30), (1, 11), (1, 10)];
        let index = DenseTitleIndex::new(&titles, &companies).unwrap();
        let rows: Vec<_> = index
            .execute(&vec![(5, 1), (4, 2), (-1, 3), (1, 4), (2, 5), (9, 6)])
            .into_iter()
            .map(|row| (row.t_id, row.ci_id, row.mc_id))
            .collect();
        assert_eq!(rows, [(4, 2, 40), (1, 4, 10), (1, 4, 11), (1, 4, 10)]);
        assert!(DenseTitleIndex::new(&vec![(1, 1), (1, 1)], &companies).is_none());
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
