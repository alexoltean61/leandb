use crate::schema::{Db, MovieInfo, MovieInfoIdx, RowTMiMiIdxMk, Title};

/*
SELECT t.id, mi.id, mi_idx.id, mk.id FROM title t,movie_info mi,movie_info_idx mi_idx,movie_keyword mk
    WHERE t.id=mi.movie_id AND t.id=mk.movie_id AND t.id=mi_idx.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.kind_id=T_KIND_ID AND mi.info_type_id=MI_INFO_TYPE_ID AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID;
*/
pub fn query<
    const T_PRODUCTION_YEAR_GT: i32,
    const T_KIND_ID: i32,
    const MI_INFO_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTMiMiIdxMk> {
    let mut res: Vec<RowTMiMiIdxMk> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.kind_id == T_KIND_ID {
            join_mi::<{ MI_INFO_TYPE_ID }, { MI_IDX_INFO_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<const MI_INFO_TYPE_ID: i32, const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    res: &mut Vec<RowTMiMiIdxMk>,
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
    res: &mut Vec<RowTMiMiIdxMk>,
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
    res: &mut Vec<RowTMiMiIdxMk>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            res.push(RowTMiMiIdxMk {
                t_id: t.id,
                mi_id: mi.id,
                mi_idx_id: mi_idx.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 38: T_PRODUCTION_YEAR_GT=2010, T_KIND_ID=1, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q38(db: &Db) -> Vec<RowTMiMiIdxMk> {
    query::<2010, 1, 8, 101>(db)
}
