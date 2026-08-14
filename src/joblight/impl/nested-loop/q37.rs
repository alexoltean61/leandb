use crate::schema::{Db, MovieCompanies, MovieInfo, RowTMiMcMiIdx, Title};

/*
SELECT t.id, mi.id, mc.id, mi_idx.id FROM title t,movie_info mi,movie_companies mc,movie_info_idx mi_idx
    WHERE t.id=mi.movie_id AND t.id=mc.movie_id AND t.id=mi_idx.movie_id AND t.kind_id=T_KIND_ID AND mc.company_type_id=MC_COMPANY_TYPE_ID AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND mi.info_type_id=MI_INFO_TYPE_ID;
*/
pub fn query<
    const T_KIND_ID: i32,
    const MC_COMPANY_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTMiMcMiIdx> {
    let mut res: Vec<RowTMiMcMiIdx> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.kind_id == T_KIND_ID {
            join_mi::<{ MC_COMPANY_TYPE_ID }, { MI_IDX_INFO_TYPE_ID }, { MI_INFO_TYPE_ID }>(
                db, t, &mut res,
            );
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<
    const MC_COMPANY_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
>(
    db: &Db,
    t: &Title,
    res: &mut Vec<RowTMiMcMiIdx>,
) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id && mi.info_type_id == MI_INFO_TYPE_ID {
            join_mc::<{ MC_COMPANY_TYPE_ID }, { MI_IDX_INFO_TYPE_ID }>(db, t, mi, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc<const MC_COMPANY_TYPE_ID: i32, const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    res: &mut Vec<RowTMiMcMiIdx>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id && mc.company_type_id == MC_COMPANY_TYPE_ID {
            join_mi_idx::<{ MI_IDX_INFO_TYPE_ID }>(db, t, mi, mc, res);
        }
    }
}

// Rows of `movie_info_idx` that join with the rows bound so far.
pub fn join_mi_idx<const MI_IDX_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mc: &MovieCompanies,
    res: &mut Vec<RowTMiMcMiIdx>,
) {
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if t.id == mi_idx.movie_id && mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            res.push(RowTMiMcMiIdx {
                t_id: t.id,
                mi_id: mi.id,
                mc_id: mc.id,
                mi_idx_id: mi_idx.id,
            });
        }
    }
}

// Query 37: T_KIND_ID=1, MC_COMPANY_TYPE_ID=2, MI_IDX_INFO_TYPE_ID=101, MI_INFO_TYPE_ID=16.
pub fn q37(db: &Db) -> Vec<RowTMiMcMiIdx> {
    query::<1, 2, 101, 16>(db)
}
