//! Projected inputs and entry point for JOB-light Q61.

use super::super::q61::execute;
use crate::schema::RowTMiMiIdxCiMk;

pub struct MovieInfo {
    pub movie_id: i32,
    pub id: i32,
    pub info_type_id: i32,
}

pub struct CompactDb {
    pub title_ids: Vec<i32>,
    pub movie_infos: Vec<MovieInfo>,
    pub movie_info_idxs: Vec<MovieInfo>,
    /// Each pair is (movie_id, row id).
    pub cast_infos: Vec<(i32, i32)>,
    /// Each pair is (movie_id, row id).
    pub movie_keywords: Vec<(i32, i32)>,
}

pub fn q61_compact(db: &CompactDb) -> Vec<RowTMiMiIdxCiMk> {
    execute(db)
}
