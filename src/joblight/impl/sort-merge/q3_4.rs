use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowMcTMiIdx};

/*
SELECT mc.id, t.id, mi_idx.id FROM movie_companies mc,title t,movie_info_idx mi_idx
    WHERE t.id=mc.movie_id AND t.id=mi_idx.movie_id AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND mc.company_type_id=MC_COMPANY_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const MI_IDX_INFO_TYPE_ID: i32,
    const MC_COMPANY_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
>(
    db: &Db,
) -> Vec<RowMcTMiIdx> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if mc.company_type_id == MC_COMPANY_TYPE_ID {
            mc_rows.push((mc.movie_id, mc.id));
        }
    }
    sort_by_movie_id(&mut mc_rows);
    inputs.push(mc_rows);
    positions.push(0);
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            t_rows.push((t.id, t.id));
        }
    }
    sort_by_movie_id(&mut t_rows);
    inputs.push(t_rows);
    positions.push(0);
    let mut mi_idx_rows = Vec::new();
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            mi_idx_rows.push((mi_idx.movie_id, mi_idx.id));
        }
    }
    sort_by_movie_id(&mut mi_idx_rows);
    inputs.push(mi_idx_rows);
    positions.push(0);

    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &mut positions) {
        for mc in groups[0].0..groups[0].1 {
            for t in groups[1].0..groups[1].1 {
                for mi_idx in groups[2].0..groups[2].1 {
                    res.push(RowMcTMiIdx {
                        mc_id: inputs[0][mc].1,
                        t_id: inputs[1][t].1,
                        mi_idx_id: inputs[2][mi_idx].1,
                    });
                }
            }
        }
    }
    res
}

// Query 3: MI_IDX_INFO_TYPE_ID=112, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=2010.
pub fn q3(db: &Db) -> Vec<RowMcTMiIdx> {
    query::<112, 2, 2010>(db)
}

// Query 4: MI_IDX_INFO_TYPE_ID=113, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=2000.
pub fn q4(db: &Db) -> Vec<RowMcTMiIdx> {
    query::<113, 2, 2000>(db)
}
