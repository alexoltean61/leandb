use crate::schema::{CastInfo, Db, MovieKeyword, RowTCiMkMiIdx, Title};

/*
SELECT t.id, ci.id, mk.id, mi_idx.id FROM title t,cast_info ci,movie_keyword mk,movie_info_idx mi_idx
    WHERE t.id=mk.movie_id AND t.id=ci.movie_id AND t.id=mi_idx.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.kind_id=T_KIND_ID AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID;
*/
pub fn query<
    const T_PRODUCTION_YEAR_GT: i32,
    const T_KIND_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTCiMkMiIdx> {
    let mut res: Vec<RowTCiMkMiIdx> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.kind_id == T_KIND_ID {
            join_ci::<{ MI_IDX_INFO_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `cast_info` that join with the rows bound so far.
pub fn join_ci<const MI_IDX_INFO_TYPE_ID: i32>(db: &Db, t: &Title, res: &mut Vec<RowTCiMkMiIdx>) {
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if t.id == ci.movie_id {
            join_mk::<{ MI_IDX_INFO_TYPE_ID }>(db, t, ci, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk<const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    ci: &CastInfo,
    res: &mut Vec<RowTCiMkMiIdx>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            join_mi_idx::<{ MI_IDX_INFO_TYPE_ID }>(db, t, ci, mk, res);
        }
    }
}

// Rows of `movie_info_idx` that join with the rows bound so far.
pub fn join_mi_idx<const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    ci: &CastInfo,
    mk: &MovieKeyword,
    res: &mut Vec<RowTCiMkMiIdx>,
) {
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if t.id == mi_idx.movie_id && mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            res.push(RowTCiMkMiIdx {
                t_id: t.id,
                ci_id: ci.id,
                mk_id: mk.id,
                mi_idx_id: mi_idx.id,
            });
        }
    }
}

// Query 63: T_PRODUCTION_YEAR_GT=2000, T_KIND_ID=1, MI_IDX_INFO_TYPE_ID=101.
pub fn q63(db: &Db) -> Vec<RowTCiMkMiIdx> {
    query::<2000, 1, 101>(db)
}

// Query 64: T_PRODUCTION_YEAR_GT=2005, T_KIND_ID=1, MI_IDX_INFO_TYPE_ID=101.
pub fn q64(db: &Db) -> Vec<RowTCiMkMiIdx> {
    query::<2005, 1, 101>(db)
}
