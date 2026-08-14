// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowTMiMk};

/*
SELECT t.id, mi.id, mk.id FROM title t,movie_info mi,movie_keyword mk
    WHERE t.id=mi.movie_id AND t.id=mk.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<RowTMiMk> {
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
    let mut mi_rows = Vec::new();
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        mi_rows.push((mi.movie_id, mi.id));
    }
    mi_rows
}

fn scan_2(db: &Db) -> Vec<(i32, i32)> {
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        mk_rows.push((mk.movie_id, mk.id));
    }
    mk_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowTMiMk>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowTMiMk>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowTMiMk>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        res.push(RowTMiMk {
            t_id: id_0,
            mi_id: id_1,
            mk_id: id_2,
        });
    }
}

// Query 6: T_PRODUCTION_YEAR_GT=2005.
pub fn q6(db: &Db) -> Vec<RowTMiMk> {
    query::<2005>(db)
}

// Query 7: T_PRODUCTION_YEAR_GT=2010.
pub fn q7(db: &Db) -> Vec<RowTMiMk> {
    query::<2010>(db)
}

// Query 8: T_PRODUCTION_YEAR_GT=1990.
pub fn q8(db: &Db) -> Vec<RowTMiMk> {
    query::<1990>(db)
}
