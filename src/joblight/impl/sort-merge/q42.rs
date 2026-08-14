use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowTMiMcMk};

/*
SELECT t.id, mi.id, mc.id, mk.id FROM title t,movie_info mi,movie_companies mc,movie_keyword mk
    WHERE t.id=mi.movie_id AND t.id=mk.movie_id AND t.id=mc.movie_id AND mi.info_type_id=MI_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const MI_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMiMcMk> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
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
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        mc_rows.push((mc.movie_id, mc.id));
    }
    sort_by_movie_id(&mut mc_rows);
    inputs.push(mc_rows);
    positions.push(0);
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        mk_rows.push((mk.movie_id, mk.id));
    }
    sort_by_movie_id(&mut mk_rows);
    inputs.push(mk_rows);
    positions.push(0);

    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &mut positions) {
        for t in groups[0].0..groups[0].1 {
            for mi in groups[1].0..groups[1].1 {
                for mc in groups[2].0..groups[2].1 {
                    for mk in groups[3].0..groups[3].1 {
                        res.push(RowTMiMcMk {
                            t_id: inputs[0][t].1,
                            mi_id: inputs[1][mi].1,
                            mc_id: inputs[2][mc].1,
                            mk_id: inputs[3][mk].1,
                        });
                    }
                }
            }
        }
    }
    res
}

// Query 42: MI_INFO_TYPE_ID=16, T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2010.
pub fn q42(db: &Db) -> Vec<RowTMiMcMk> {
    query::<16, 2005, 2010>(db)
}
