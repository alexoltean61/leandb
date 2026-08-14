use crate::schema::{CastInfo, Db, MovieInfo, MovieInfoIdx, RowTMiMiIdxCiMk, Title};

/*
SELECT t.id, mi.id, mi_idx.id, ci.id, mk.id FROM title t,movie_info mi,movie_info_idx mi_idx,cast_info ci,movie_keyword mk
    WHERE t.id=mi.movie_id AND t.id=mi_idx.movie_id AND t.id=ci.movie_id AND t.id=mk.movie_id AND mi.info_type_id=MI_INFO_TYPE_ID AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
pub fn query<
    const MI_INFO_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
>(
    db: &Db,
) -> Vec<RowTMiMiIdxCiMk> {
    let mut res: Vec<RowTMiMiIdxCiMk> = Vec::new();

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
    res: &mut Vec<RowTMiMiIdxCiMk>,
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
    res: &mut Vec<RowTMiMiIdxCiMk>,
) {
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if t.id == mi_idx.movie_id && mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            join_ci(db, t, mi, mi_idx, res);
        }
    }
}

// Rows of `cast_info` that join with the rows bound so far.
pub fn join_ci(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mi_idx: &MovieInfoIdx,
    res: &mut Vec<RowTMiMiIdxCiMk>,
) {
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if t.id == ci.movie_id {
            join_mk(db, t, mi, mi_idx, ci, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mi_idx: &MovieInfoIdx,
    ci: &CastInfo,
    res: &mut Vec<RowTMiMiIdxCiMk>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            res.push(RowTMiMiIdxCiMk {
                t_id: t.id,
                mi_id: mi.id,
                mi_idx_id: mi_idx.id,
                ci_id: ci.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 62: MI_INFO_TYPE_ID=3, MI_IDX_INFO_TYPE_ID=100, T_PRODUCTION_YEAR_GT=2010.
pub fn q62(db: &Db) -> Vec<RowTMiMiIdxCiMk> {
    query::<3, 100, 2010>(db)
}

// Query 70: MI_INFO_TYPE_ID=3, MI_IDX_INFO_TYPE_ID=100, T_PRODUCTION_YEAR_GT=2000.
pub fn q70(db: &Db) -> Vec<RowTMiMiIdxCiMk> {
    query::<3, 100, 2000>(db)
}
