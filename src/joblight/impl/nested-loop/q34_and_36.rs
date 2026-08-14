use crate::schema::{Db, MovieInfo, MovieInfoIdx, RowTMiMiIdxMc, Title};

/*
SELECT t.id, mi.id, mi_idx.id, mc.id FROM title t,movie_info mi,movie_info_idx mi_idx,movie_companies mc
    WHERE t.id=mi.movie_id AND t.id=mi_idx.movie_id AND t.id=mc.movie_id AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND mi.info_type_id=MI_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT AND mc.company_type_id=MC_COMPANY_TYPE_ID;
*/
pub fn query<
    const MI_IDX_INFO_TYPE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
    const MC_COMPANY_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTMiMiIdxMc> {
    let mut res: Vec<RowTMiMiIdxMc> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.production_year < T_PRODUCTION_YEAR_LT {
            join_mi::<{ MI_IDX_INFO_TYPE_ID }, { MI_INFO_TYPE_ID }, { MC_COMPANY_TYPE_ID }>(
                db, t, &mut res,
            );
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<
    const MI_IDX_INFO_TYPE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
    const MC_COMPANY_TYPE_ID: i32,
>(
    db: &Db,
    t: &Title,
    res: &mut Vec<RowTMiMiIdxMc>,
) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id && mi.info_type_id == MI_INFO_TYPE_ID {
            join_mi_idx::<{ MI_IDX_INFO_TYPE_ID }, { MC_COMPANY_TYPE_ID }>(db, t, mi, res);
        }
    }
}

// Rows of `movie_info_idx` that join with the rows bound so far.
pub fn join_mi_idx<const MI_IDX_INFO_TYPE_ID: i32, const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    res: &mut Vec<RowTMiMiIdxMc>,
) {
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if t.id == mi_idx.movie_id && mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            join_mc::<{ MC_COMPANY_TYPE_ID }>(db, t, mi, mi_idx, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc<const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mi_idx: &MovieInfoIdx,
    res: &mut Vec<RowTMiMiIdxMc>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id && mc.company_type_id == MC_COMPANY_TYPE_ID {
            res.push(RowTMiMiIdxMc {
                t_id: t.id,
                mi_id: mi.id,
                mi_idx_id: mi_idx.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 34: MI_IDX_INFO_TYPE_ID=101, MI_INFO_TYPE_ID=3, T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2008, MC_COMPANY_TYPE_ID=2.
pub fn q34(db: &Db) -> Vec<RowTMiMiIdxMc> {
    query::<101, 3, 2005, 2008, 2>(db)
}

// Query 36: MI_IDX_INFO_TYPE_ID=101, MI_INFO_TYPE_ID=3, T_PRODUCTION_YEAR_GT=2000, T_PRODUCTION_YEAR_LT=2010, MC_COMPANY_TYPE_ID=2.
pub fn q36(db: &Db) -> Vec<RowTMiMiIdxMc> {
    query::<101, 3, 2000, 2010, 2>(db)
}
