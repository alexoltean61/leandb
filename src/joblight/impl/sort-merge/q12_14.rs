use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowTMiMc};

/*
SELECT t.id, mi.id, mc.id FROM title t,movie_info mi,movie_companies mc
    WHERE t.id=mi.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND mc.company_type_id=MC_COMPANY_TYPE_ID;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
) -> Vec<RowTMiMc> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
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
    let mut mi_rows = Vec::new();
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        mi_rows.push((mi.movie_id, mi.id));
    }
    sort_by_movie_id(&mut mi_rows);
    inputs.push(mi_rows);
    positions.push(0);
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

    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &mut positions) {
        for t in groups[0].0..groups[0].1 {
            for mi in groups[1].0..groups[1].1 {
                for mc in groups[2].0..groups[2].1 {
                    res.push(RowTMiMc {
                        t_id: inputs[0][t].1,
                        mi_id: inputs[1][mi].1,
                        mc_id: inputs[2][mc].1,
                    });
                }
            }
        }
    }
    res
}

// Query 12: T_PRODUCTION_YEAR_GT=2005, MC_COMPANY_TYPE_ID=2.
pub fn q12(db: &Db) -> Vec<RowTMiMc> {
    query::<2005, 2>(db)
}

// Query 13: T_PRODUCTION_YEAR_GT=2010, MC_COMPANY_TYPE_ID=2.
pub fn q13(db: &Db) -> Vec<RowTMiMc> {
    query::<2010, 2>(db)
}

// Query 14: T_PRODUCTION_YEAR_GT=1990, MC_COMPANY_TYPE_ID=2.
pub fn q14(db: &Db) -> Vec<RowTMiMc> {
    query::<1990, 2>(db)
}
