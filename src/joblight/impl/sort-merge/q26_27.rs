use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowCiTMc};

/*
SELECT ci.id, t.id, mc.id FROM cast_info ci,title t,movie_companies mc
    WHERE t.id=ci.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT AND ci.role_id=CI_ROLE_ID;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
    const CI_ROLE_ID: i32,
>(
    db: &Db,
) -> Vec<RowCiTMc> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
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
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.production_year < T_PRODUCTION_YEAR_LT {
            t_rows.push((t.id, t.id));
        }
    }
    sort_by_movie_id(&mut t_rows);
    inputs.push(t_rows);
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
        for ci in groups[0].0..groups[0].1 {
            for t in groups[1].0..groups[1].1 {
                for mc in groups[2].0..groups[2].1 {
                    res.push(RowCiTMc {
                        ci_id: inputs[0][ci].1,
                        t_id: inputs[1][t].1,
                        mc_id: inputs[2][mc].1,
                    });
                }
            }
        }
    }
    res
}

// Query 26: T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2015, CI_ROLE_ID=2.
pub fn q26(db: &Db) -> Vec<RowCiTMc> {
    query::<2005, 2015, 2>(db)
}

// Query 27: T_PRODUCTION_YEAR_GT=2007, T_PRODUCTION_YEAR_LT=2010, CI_ROLE_ID=2.
pub fn q27(db: &Db) -> Vec<RowCiTMc> {
    query::<2007, 2010, 2>(db)
}
