use crate::schema::{Db, MovieInfo, MovieInfoIdx, MovieKeyword, RowTMiMiIdxMkMc, Title};

/*
SELECT t.id, mi.id, mi_idx.id, mk.id, mc.id FROM title t,movie_info mi,movie_info_idx mi_idx,movie_keyword mk,movie_companies mc
    WHERE t.id=mi.movie_id AND t.id=mk.movie_id AND t.id=mi_idx.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND mi.info_type_id=MI_INFO_TYPE_ID AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID;
*/
pub fn query<
    const T_PRODUCTION_YEAR_GT: i32,
    const MI_INFO_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTMiMiIdxMkMc> {
    let mut res: Vec<RowTMiMiIdxMkMc> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            join_mi::<{ MI_INFO_TYPE_ID }, { MI_IDX_INFO_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<const MI_INFO_TYPE_ID: i32, const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    res: &mut Vec<RowTMiMiIdxMkMc>,
) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id && mi.info_type_id == MI_INFO_TYPE_ID {
            join_mi_idx::<{ MI_IDX_INFO_TYPE_ID }>(db, t, mi, res);
        }
    }
}

// Rows of `movie_info_idx` that join with the rows bound so far.
pub fn join_mi_idx<const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    res: &mut Vec<RowTMiMiIdxMkMc>,
) {
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if t.id == mi_idx.movie_id && mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            join_mk(db, t, mi, mi_idx, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mi_idx: &MovieInfoIdx,
    res: &mut Vec<RowTMiMiIdxMkMc>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            join_mc(db, t, mi, mi_idx, mk, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mi_idx: &MovieInfoIdx,
    mk: &MovieKeyword,
    res: &mut Vec<RowTMiMiIdxMkMc>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id {
            res.push(RowTMiMiIdxMkMc {
                t_id: t.id,
                mi_id: mi.id,
                mi_idx_id: mi_idx.id,
                mk_id: mk.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 56: T_PRODUCTION_YEAR_GT=2008, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q56(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2008, 8, 101>(db)
}

// Query 57: T_PRODUCTION_YEAR_GT=2009, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q57(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2009, 8, 101>(db)
}

// Query 66: T_PRODUCTION_YEAR_GT=2000, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q66(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2000, 8, 101>(db)
}

// Query 67: T_PRODUCTION_YEAR_GT=2005, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q67(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2005, 8, 101>(db)
}
