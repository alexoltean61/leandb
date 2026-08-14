//! Q24 groups company payloads once and probes them with role-4 cast rows.

use crate::schema::{Db, RowCiTMc};
use crate::tuned::index::{KeyIndex, filled};
use crate::tuned::join::{GroupColumn, group_column};

const ROLE_ID: i32 = 4;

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

struct CompanyIndex {
    keys: KeyIndex,
    title_counts: Vec<usize>,
    companies: GroupColumn,
}

impl CompanyIndex {
    fn new(title_ids: &Vec<i32>, companies: &Vec<(i32, i32)>) -> Self {
        let keys = KeyIndex::new(companies);
        let groups = keys.len();
        let mut title_counts = filled(groups, 0);
        let mut group_ids = filled(groups, 0);
        for i in 0..title_ids.len() {
            if let Some(group) = keys.lookup(title_ids[i]) {
                title_counts[group] += 1;
                group_ids[group] = group + 1;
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
    fn emit(&self, movie_id: i32, cast_id: i32, output: &mut Vec<RowCiTMc>) {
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

pub fn q24_compact(db: &CompactDb) -> Vec<RowCiTMc> {
    let index = CompanyIndex::new(&db.title_ids, &db.movie_companies);
    let mut output = Vec::new();
    for i in 0..db.cast_infos.len() {
        let cast = &db.cast_infos[i];
        if cast.role_id == ROLE_ID {
            index.emit(cast.movie_id, cast.id, &mut output);
        }
    }
    output
}

pub fn q24(db: &Db) -> Vec<RowCiTMc> {
    let mut title_ids = Vec::new();
    for i in 0..db.titles.len() {
        title_ids.push(db.titles[i].id);
    }
    let mut companies = Vec::new();
    for i in 0..db.movie_companies.len() {
        let company = &db.movie_companies[i];
        companies.push((company.movie_id, company.id));
    }

    let index = CompanyIndex::new(&title_ids, &companies);
    let mut output = Vec::new();
    for i in 0..db.cast_infos.len() {
        let cast = &db.cast_infos[i];
        if cast.role_id == ROLE_ID {
            index.emit(cast.movie_id, cast.id, &mut output);
        }
    }
    output
}
