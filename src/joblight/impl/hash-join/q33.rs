// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowTMkMc};

/*
SELECT t.id, mk.id, mc.id FROM title t,movie_keyword mk,movie_companies mc
    WHERE t.id=mk.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<RowTMkMc> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<T_PRODUCTION_YEAR_GT>(db));
    inputs.push(scan_1(db));
    inputs.push(scan_2(db));
    let plan = build_plan(&inputs);
    let mut position = 0;
    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &plan, &mut position) {
        emit_0(&groups, &mut res);
    }
    res
}

fn scan_0<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            t_rows.push((t.id, t.id));
        }
    }
    t_rows
}

fn scan_1(db: &Db) -> Vec<(i32, i32)> {
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        mk_rows.push((mk.movie_id, mk.id));
    }
    mk_rows
}

fn scan_2(db: &Db) -> Vec<(i32, i32)> {
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        mc_rows.push((mc.movie_id, mc.id));
    }
    mc_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowTMkMc>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowTMkMc>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowTMkMc>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        res.push(RowTMkMc {
            t_id: id_0,
            mk_id: id_1,
            mc_id: id_2,
        });
    }
}

// Query 33: T_PRODUCTION_YEAR_GT=1950.
pub fn q33(db: &Db) -> Vec<RowTMkMc> {
    query::<1950>(db)
}
