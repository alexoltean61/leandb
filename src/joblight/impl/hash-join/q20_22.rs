// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowCiT};

/*
SELECT ci.id, t.id FROM cast_info ci,title t
    WHERE t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const T_PRODUCTION_YEAR_LT: i32>(
    db: &Db,
) -> Vec<RowCiT> {
    let mut inputs = Vec::new();
    inputs.push(scan_0(db));
    inputs.push(scan_1::<T_PRODUCTION_YEAR_GT, T_PRODUCTION_YEAR_LT>(db));
    let plan = build_plan(&inputs);
    let mut position = 0;
    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &plan, &mut position) {
        emit_0(&groups, &mut res);
    }
    res
}

fn scan_0(db: &Db) -> Vec<(i32, i32)> {
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        ci_rows.push((ci.movie_id, ci.id));
    }
    ci_rows
}

fn scan_1<const T_PRODUCTION_YEAR_GT: i32, const T_PRODUCTION_YEAR_LT: i32>(
    db: &Db,
) -> Vec<(i32, i32)> {
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.production_year < T_PRODUCTION_YEAR_LT {
            t_rows.push((t.id, t.id));
        }
    }
    t_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowCiT>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowCiT>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        res.push(RowCiT {
            ci_id: id_0,
            t_id: id_1,
        });
    }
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
