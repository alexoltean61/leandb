//! Q24 groups company payloads once and probes them with role-4 cast rows.

use crate::schema::RowCiTMc;
use crate::optimized::index::{KeyIndex, filled};
use crate::optimized::join::{GroupColumn, group_column};

pub(super) const ROLE_ID: i32 = 4;

pub(super) struct CompanyIndex {
    keys: KeyIndex,
    title_counts: Vec<usize>,
    companies: GroupColumn,
}

impl CompanyIndex {
    pub(super) fn new(title_ids: &Vec<i32>, companies: &Vec<(i32, i32)>) -> Self {
        let keys = KeyIndex::new(companies);
        let groups = keys.len();
        let mut title_counts = filled(groups, 0);
        let mut group_ids = filled(groups, 0);
        for i in 0..title_ids.len() {
            if let Some(group) = keys.lookup(title_ids[i]) {
                title_counts[group] += 1;
                let code = group + 1;
                group_ids[group] = code;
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
    pub(super) fn emit(&self, movie_id: i32, cast_id: i32, output: &mut Vec<RowCiTMc>) {
        if let Some(group) = self.keys.lookup(movie_id) {
            let start = self.companies.offsets[group];
            let end = self.companies.offsets[group + 1];
            // Equal title IDs contribute one copy of the company group per title row.
            for _ in 0..self.title_counts[group] {
                for position in start..end {
                    output.push(RowCiTMc {
                        ci_id: cast_id,
                        t_id: movie_id,
                        mc_id: self.companies.values[position],
                    });
                }
            }
        }
    }
}

pub use super::full::q24::q24;
