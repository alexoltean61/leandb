use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowTCiMc};

/*
SELECT t.id, ci.id, mc.id FROM title t,cast_info ci,movie_companies mc
    WHERE t.id=mc.movie_id AND t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND ci.role_id=CI_ROLE_ID;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const CI_ROLE_ID: i32>(db: &Db) -> Vec<RowTCiMc> {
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
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if ci.role_id == CI_ROLE_ID {
            ci_rows.push((ci.movie_id, ci.id));
        }
    }
    sort_by_movie_id(&mut ci_rows);
    inputs.push(ci_rows);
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
            for ci in groups[1].0..groups[1].1 {
                for mc in groups[2].0..groups[2].1 {
                    res.push(RowTCiMc {
                        t_id: inputs[0][t].1,
                        ci_id: inputs[1][ci].1,
                        mc_id: inputs[2][mc].1,
                    });
                }
            }
        }
    }
    res
}

// Query 28: T_PRODUCTION_YEAR_GT=2005, CI_ROLE_ID=1.
pub fn q28(db: &Db) -> Vec<RowTCiMc> {
    query::<2005, 1>(db)
}

// Query 29: T_PRODUCTION_YEAR_GT=2010, CI_ROLE_ID=1.
pub fn q29(db: &Db) -> Vec<RowTCiMc> {
    query::<2010, 1>(db)
}
