use crate::schema::{Db, MovieInfoIdx, RowTMiIdxMk, Title};

/*
SELECT t.id, mi_idx.id, mk.id FROM title t,movie_info_idx mi_idx,movie_keyword mk
    WHERE t.id=mi_idx.movie_id AND t.id=mk.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
) -> Vec<RowTMiIdxMk> {
    let mut res: Vec<RowTMiIdxMk> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            join_mi_idx::<{ MI_IDX_INFO_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info_idx` that join with the rows bound so far.
pub fn join_mi_idx<const MI_IDX_INFO_TYPE_ID: i32>(db: &Db, t: &Title, res: &mut Vec<RowTMiIdxMk>) {
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if t.id == mi_idx.movie_id && mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            join_mk(db, t, mi_idx, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(db: &Db, t: &Title, mi_idx: &MovieInfoIdx, res: &mut Vec<RowTMiIdxMk>) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            res.push(RowTMiIdxMk {
                t_id: t.id,
                mi_idx_id: mi_idx.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 9: T_PRODUCTION_YEAR_GT=2005, MI_IDX_INFO_TYPE_ID=101.
pub fn q9(db: &Db) -> Vec<RowTMiIdxMk> {
    query::<2005, 101>(db)
}

// Query 10: T_PRODUCTION_YEAR_GT=2010, MI_IDX_INFO_TYPE_ID=101.
pub fn q10(db: &Db) -> Vec<RowTMiIdxMk> {
    query::<2010, 101>(db)
}

// Query 11: T_PRODUCTION_YEAR_GT=1990, MI_IDX_INFO_TYPE_ID=101.
pub fn q11(db: &Db) -> Vec<RowTMiIdxMk> {
    query::<1990, 101>(db)
}
