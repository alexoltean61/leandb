//! Compact input and execution for Q24.

use crate::schema::RowCiTMc;
use super::super::q24::{CompanyIndex, ROLE_ID};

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
