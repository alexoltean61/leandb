// Shared row and database types for the JOB-light queries in `q[N].rs`.
//
// Nullable SQL columns are plain values here, because the queries in
// `src/joblight/joblight_no_agg.sql` assume a database without nulls.

// Row of table `title`.
pub struct Title {
    pub id: i32,
    pub title: String,
    pub imdb_index: String,
    pub kind_id: i32,
    pub production_year: i32,
    pub imdb_id: i32,
    pub phonetic_code: String,
    pub episode_of_id: i32,
    pub season_nr: i32,
    pub episode_nr: i32,
    pub series_years: String,
    pub md5sum: String,
}

// Row of table `cast_info`.
pub struct CastInfo {
    pub id: i32,
    pub person_id: i32,
    pub movie_id: i32,
    pub person_role_id: i32,
    pub note: String,
    pub nr_order: i32,
    pub role_id: i32,
}

// Row of table `movie_companies`.
pub struct MovieCompanies {
    pub id: i32,
    pub movie_id: i32,
    pub company_id: i32,
    pub company_type_id: i32,
    pub note: String,
}

// Row of table `movie_info`.
pub struct MovieInfo {
    pub id: i32,
    pub movie_id: i32,
    pub info_type_id: i32,
    pub info: String,
    pub note: String,
}

// Row of table `movie_info_idx`.
pub struct MovieInfoIdx {
    pub id: i32,
    pub movie_id: i32,
    pub info_type_id: i32,
    pub info: String,
    pub note: String,
}

// Row of table `movie_keyword`.
pub struct MovieKeyword {
    pub id: i32,
    pub movie_id: i32,
    pub keyword_id: i32,
}

pub struct Db {
    pub titles: Vec<Title>,
    pub cast_infos: Vec<CastInfo>,
    pub movie_companies: Vec<MovieCompanies>,
    pub movie_infos: Vec<MovieInfo>,
    pub movie_info_idxs: Vec<MovieInfoIdx>,
    pub movie_keywords: Vec<MovieKeyword>,
}

// Result row: mc.id, t.id, mi_idx.id.
pub struct RowMcTMiIdx {
    pub mc_id: i32,
    pub t_id: i32,
    pub mi_idx_id: i32,
}

// Result row: mc.id, t.id, mk.id.
pub struct RowMcTMk {
    pub mc_id: i32,
    pub t_id: i32,
    pub mk_id: i32,
}

// Result row: t.id, mi.id, mk.id.
pub struct RowTMiMk {
    pub t_id: i32,
    pub mi_id: i32,
    pub mk_id: i32,
}

// Result row: t.id, mi_idx.id, mk.id.
pub struct RowTMiIdxMk {
    pub t_id: i32,
    pub mi_idx_id: i32,
    pub mk_id: i32,
}

// Result row: t.id, mi.id, mc.id.
pub struct RowTMiMc {
    pub t_id: i32,
    pub mi_id: i32,
    pub mc_id: i32,
}

// Result row: mk.id, t.id, ci.id.
pub struct RowMkTCi {
    pub mk_id: i32,
    pub t_id: i32,
    pub ci_id: i32,
}

// Result row: ci.id, t.id.
pub struct RowCiT {
    pub ci_id: i32,
    pub t_id: i32,
}

// Result row: ci.id, t.id, mc.id.
pub struct RowCiTMc {
    pub ci_id: i32,
    pub t_id: i32,
    pub mc_id: i32,
}

// Result row: t.id, ci.id, mc.id.
pub struct RowTCiMc {
    pub t_id: i32,
    pub ci_id: i32,
    pub mc_id: i32,
}

// Result row: t.id, mk.id, mc.id.
pub struct RowTMkMc {
    pub t_id: i32,
    pub mk_id: i32,
    pub mc_id: i32,
}

// Result row: t.id, mi.id, mi_idx.id, mc.id.
pub struct RowTMiMiIdxMc {
    pub t_id: i32,
    pub mi_id: i32,
    pub mi_idx_id: i32,
    pub mc_id: i32,
}

// Result row: t.id, mi.id, mc.id, mi_idx.id.
pub struct RowTMiMcMiIdx {
    pub t_id: i32,
    pub mi_id: i32,
    pub mc_id: i32,
    pub mi_idx_id: i32,
}

// Result row: t.id, mi.id, mi_idx.id, mk.id.
pub struct RowTMiMiIdxMk {
    pub t_id: i32,
    pub mi_id: i32,
    pub mi_idx_id: i32,
    pub mk_id: i32,
}

// Result row: t.id, mi.id, mc.id, mk.id.
pub struct RowTMiMcMk {
    pub t_id: i32,
    pub mi_id: i32,
    pub mc_id: i32,
    pub mk_id: i32,
}

// Result row: ci.id, t.id, mk.id, mc.id.
pub struct RowCiTMkMc {
    pub ci_id: i32,
    pub t_id: i32,
    pub mk_id: i32,
    pub mc_id: i32,
}

// Result row: t.id, mi.id, mi_idx.id, ci.id.
pub struct RowTMiMiIdxCi {
    pub t_id: i32,
    pub mi_id: i32,
    pub mi_idx_id: i32,
    pub ci_id: i32,
}

// Result row: t.id, mi.id, mc.id, ci.id.
pub struct RowTMiMcCi {
    pub t_id: i32,
    pub mi_id: i32,
    pub mc_id: i32,
    pub ci_id: i32,
}

// Result row: t.id, ci.id, mk.id.
pub struct RowTCiMk {
    pub t_id: i32,
    pub ci_id: i32,
    pub mk_id: i32,
}

// Result row: t.id, mk.id, mc.id, mi.id.
pub struct RowTMkMcMi {
    pub t_id: i32,
    pub mk_id: i32,
    pub mc_id: i32,
    pub mi_id: i32,
}

// Result row: t.id, mi.id, mi_idx.id, mk.id, mc.id.
pub struct RowTMiMiIdxMkMc {
    pub t_id: i32,
    pub mi_id: i32,
    pub mi_idx_id: i32,
    pub mk_id: i32,
    pub mc_id: i32,
}

// Result row: t.id, mi.id, mc.id, ci.id, mk.id.
pub struct RowTMiMcCiMk {
    pub t_id: i32,
    pub mi_id: i32,
    pub mc_id: i32,
    pub ci_id: i32,
    pub mk_id: i32,
}

// Result row: t.id, mi.id, mi_idx.id, ci.id, mk.id.
pub struct RowTMiMiIdxCiMk {
    pub t_id: i32,
    pub mi_id: i32,
    pub mi_idx_id: i32,
    pub ci_id: i32,
    pub mk_id: i32,
}

// Result row: t.id, ci.id, mk.id, mi_idx.id.
pub struct RowTCiMkMiIdx {
    pub t_id: i32,
    pub ci_id: i32,
    pub mk_id: i32,
    pub mi_idx_id: i32,
}
