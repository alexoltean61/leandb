use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowTCiMk};

/*
SELECT t.id, ci.id, mk.id FROM title t,cast_info ci,movie_keyword mk
    WHERE t.id=mk.movie_id AND t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.kind_id=T_KIND_ID;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const T_KIND_ID: i32>(db: &Db) -> Vec<RowTCiMk> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.kind_id == T_KIND_ID {
            t_rows.push((t.id, t.id));
        }
    }
    sort_by_movie_id(&mut t_rows);
    inputs.push(t_rows);
    positions.push(0);
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        ci_rows.push((ci.movie_id, ci.id));
    }
    sort_by_movie_id(&mut ci_rows);
    inputs.push(ci_rows);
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
            for ci in groups[1].0..groups[1].1 {
                for mk in groups[2].0..groups[2].1 {
                    res.push(RowTCiMk {
                        t_id: inputs[0][t].1,
                        ci_id: inputs[1][ci].1,
                        mk_id: inputs[2][mk].1,
                    });
                }
            }
        }
    }
    res
}

// Query 51: T_PRODUCTION_YEAR_GT=1950, T_KIND_ID=1.
pub fn q51(db: &Db) -> Vec<RowTCiMk> {
    query::<1950, 1>(db)
}

// Query 52: T_PRODUCTION_YEAR_GT=2000, T_KIND_ID=1.
pub fn q52(db: &Db) -> Vec<RowTCiMk> {
    query::<2000, 1>(db)
}
