use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowCiT};

/*
SELECT ci.id, t.id FROM cast_info ci,title t
    WHERE t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const T_PRODUCTION_YEAR_LT: i32>(
    db: &Db,
) -> Vec<RowCiT> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        ci_rows.push((ci.movie_id, ci.id));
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

    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &mut positions) {
        for ci in groups[0].0..groups[0].1 {
            for t in groups[1].0..groups[1].1 {
                res.push(RowCiT {
                    ci_id: inputs[0][ci].1,
                    t_id: inputs[1][t].1,
                });
            }
        }
    }
    res
}

// Query 20: T_PRODUCTION_YEAR_GT=1980, T_PRODUCTION_YEAR_LT=1995.
pub fn q20(db: &Db) -> Vec<RowCiT> {
    query::<1980, 1995>(db)
}

// Query 21: T_PRODUCTION_YEAR_GT=1980, T_PRODUCTION_YEAR_LT=1984.
pub fn q21(db: &Db) -> Vec<RowCiT> {
    query::<1980, 1984>(db)
}

// Query 22: T_PRODUCTION_YEAR_GT=1980, T_PRODUCTION_YEAR_LT=2010.
pub fn q22(db: &Db) -> Vec<RowCiT> {
    query::<1980, 2010>(db)
}
