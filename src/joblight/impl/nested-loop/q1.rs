use crate::schema::{Db, MovieCompanies, RowMcTMiIdx, Title};

/*
SELECT mc.id, t.id, mi_idx.id FROM movie_companies mc,title t,movie_info_idx mi_idx
    WHERE t.id=mc.movie_id AND t.id=mi_idx.movie_id AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND mc.company_type_id=MC_COMPANY_TYPE_ID;
*/
pub fn query<const MI_IDX_INFO_TYPE_ID: i32, const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
) -> Vec<RowMcTMiIdx> {
    let mut res: Vec<RowMcTMiIdx> = Vec::new();

    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if mc.company_type_id == MC_COMPANY_TYPE_ID {
            join_t::<{ MI_IDX_INFO_TYPE_ID }>(db, mc, &mut res);
        }
    }

    res
}

// Rows of `title` that join with the rows bound so far.
pub fn join_t<const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    mc: &MovieCompanies,
    res: &mut Vec<RowMcTMiIdx>,
) {
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.id == mc.movie_id {
            join_mi_idx::<{ MI_IDX_INFO_TYPE_ID }>(db, mc, t, res);
        }
    }
}

// Rows of `movie_info_idx` that join with the rows bound so far.
pub fn join_mi_idx<const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    mc: &MovieCompanies,
    t: &Title,
    res: &mut Vec<RowMcTMiIdx>,
) {
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if t.id == mi_idx.movie_id && mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            res.push(RowMcTMiIdx {
                mc_id: mc.id,
                t_id: t.id,
                mi_idx_id: mi_idx.id,
            });
        }
    }
}

// Query 1: MI_IDX_INFO_TYPE_ID=112, MC_COMPANY_TYPE_ID=2.
pub fn q1(db: &Db) -> Vec<RowMcTMiIdx> {
    query::<112, 2>(db)
}
