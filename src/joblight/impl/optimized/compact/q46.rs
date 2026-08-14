//! Compact entry point for Q46's shared planner.

use crate::schema::RowTMiMiIdxCi;
use super::super::q46::query;

pub struct Title {
    pub id: i32,
    pub production_year: i32,
}

pub struct MovieInfo {
    pub id: i32,
    pub movie_id: i32,
    pub info_type_id: i32,
}

pub struct CastInfo {
    pub id: i32,
    pub movie_id: i32,
}

pub struct CompactDb {
    pub titles: Vec<Title>,
    pub movie_infos: Vec<MovieInfo>,
    pub movie_info_idxs: Vec<MovieInfo>,
    pub cast_infos: Vec<CastInfo>,
}

pub fn q46_compact(db: &CompactDb) -> Vec<RowTMiMiIdxCi> {
    query::<3, 101, 2008, 2014>(db)
}
