use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowMkTCi};

/*
SELECT mk.id, t.id, ci.id FROM movie_keyword mk,title t,cast_info ci
    WHERE t.id=mk.movie_id AND t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND mk.keyword_id=MK_KEYWORD_ID;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<RowMkTCi> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if mk.keyword_id == MK_KEYWORD_ID {
            mk_rows.push((mk.movie_id, mk.id));
        }
    }
    sort_by_movie_id(&mut mk_rows);
    inputs.push(mk_rows);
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
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        ci_rows.push((ci.movie_id, ci.id));
    }
    sort_by_movie_id(&mut ci_rows);
    inputs.push(ci_rows);
    positions.push(0);

    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &mut positions) {
        for mk in groups[0].0..groups[0].1 {
            for t in groups[1].0..groups[1].1 {
                for ci in groups[2].0..groups[2].1 {
                    res.push(RowMkTCi {
                        mk_id: inputs[0][mk].1,
                        t_id: inputs[1][t].1,
                        ci_id: inputs[2][ci].1,
                    });
                }
            }
        }
    }
    res
}

// Query 15: T_PRODUCTION_YEAR_GT=2010, MK_KEYWORD_ID=8200.
pub fn q15(db: &Db) -> Vec<RowMkTCi> {
    query::<2010, 8200>(db)
}

// Query 17: T_PRODUCTION_YEAR_GT=2014, MK_KEYWORD_ID=8200.
pub fn q17(db: &Db) -> Vec<RowMkTCi> {
    query::<2014, 8200>(db)
}

// Query 18: T_PRODUCTION_YEAR_GT=2000, MK_KEYWORD_ID=8200.
pub fn q18(db: &Db) -> Vec<RowMkTCi> {
    query::<2000, 8200>(db)
}
