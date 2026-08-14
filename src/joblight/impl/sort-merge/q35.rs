use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowTMiMiIdxMc};

/*
SELECT t.id, mi.id, mi_idx.id, mc.id FROM title t,movie_info mi,movie_info_idx mi_idx,movie_companies mc
    WHERE t.id=mi.movie_id AND t.id=mi_idx.movie_id AND t.id=mc.movie_id AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND mi.info_type_id=MI_INFO_TYPE_ID;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const MI_IDX_INFO_TYPE_ID: i32, const MI_INFO_TYPE_ID: i32>(
    db: &Db,
) -> Vec<RowTMiMiIdxMc> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        t_rows.push((t.id, t.id));
    }
    sort_by_movie_id(&mut t_rows);
    inputs.push(t_rows);
    positions.push(0);
    let mut mi_rows = Vec::new();
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if mi.info_type_id == MI_INFO_TYPE_ID {
            mi_rows.push((mi.movie_id, mi.id));
        }
    }
    sort_by_movie_id(&mut mi_rows);
    inputs.push(mi_rows);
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
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        mc_rows.push((mc.movie_id, mc.id));
    }
    sort_by_movie_id(&mut mc_rows);
    inputs.push(mc_rows);
    positions.push(0);

    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &mut positions) {
        for t in groups[0].0..groups[0].1 {
            for mi in groups[1].0..groups[1].1 {
                for mi_idx in groups[2].0..groups[2].1 {
                    for mc in groups[3].0..groups[3].1 {
                        res.push(RowTMiMiIdxMc {
                            t_id: inputs[0][t].1,
                            mi_id: inputs[1][mi].1,
                            mi_idx_id: inputs[2][mi_idx].1,
                            mc_id: inputs[3][mc].1,
                        });
                    }
                }
            }
        }
    }
    res
}

// Query 35: MI_IDX_INFO_TYPE_ID=113, MI_INFO_TYPE_ID=105.
pub fn q35(db: &Db) -> Vec<RowTMiMiIdxMc> {
    query::<113, 105>(db)
}
