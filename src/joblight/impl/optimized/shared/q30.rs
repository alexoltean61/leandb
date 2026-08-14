//! Q30 filters titles before grouping companies and probing with cast rows.

use crate::schema::RowTCiMc;
use crate::optimized::index::{KeyIndex, filled};
use crate::optimized::join::{GroupColumn, group_column};

pub(super) const YEAR_GT: i32 = 1990;

pub(super) struct TitleIndex {
    keys: KeyIndex,
    title_counts: Vec<usize>,
    companies: GroupColumn,
}

impl TitleIndex {
    pub(super) fn new(titles: &Vec<(i32, i32)>, companies: &Vec<(i32, i32)>) -> Self {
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
    pub(super) fn emit(&self, movie_id: i32, cast_id: i32, output: &mut Vec<RowTCiMc>) {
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

pub use super::full::q30::q30;
