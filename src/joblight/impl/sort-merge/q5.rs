use super::merge::{next_group, sort_by_movie_id};
use crate::schema::{Db, RowMcTMk};

/*
SELECT mc.id, t.id, mk.id FROM movie_companies mc,title t,movie_keyword mk
    WHERE t.id=mc.movie_id AND t.id=mk.movie_id AND mk.keyword_id=MK_KEYWORD_ID;
*/
/// Sort-merge counterpart: filter/project, sort by movie ID, then merge matching runs.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<RowMcTMk> {
    let mut inputs = Vec::new();
    let mut positions = Vec::new();
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        mc_rows.push((mc.movie_id, mc.id));
    }
    sort_by_movie_id(&mut mc_rows);
    inputs.push(mc_rows);
    positions.push(0);
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        t_rows.push((t.id, t.id));
    }
    sort_by_movie_id(&mut t_rows);
    inputs.push(t_rows);
    positions.push(0);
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

    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &mut positions) {
        for mc in groups[0].0..groups[0].1 {
            for t in groups[1].0..groups[1].1 {
                for mk in groups[2].0..groups[2].1 {
                    res.push(RowMcTMk {
                        mc_id: inputs[0][mc].1,
                        t_id: inputs[1][t].1,
                        mk_id: inputs[2][mk].1,
                    });
                }
            }
        }
    }
    res
}

// Query 5: MK_KEYWORD_ID=117.
pub fn q5(db: &Db) -> Vec<RowMcTMk> {
    query::<117>(db)
}
