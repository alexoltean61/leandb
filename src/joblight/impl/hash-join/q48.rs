// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowTMiMcCi};

/*
SELECT t.id, mi.id, mc.id, ci.id FROM title t,movie_info mi,movie_companies mc,cast_info ci
    WHERE t.id=mi.movie_id AND t.id=mc.movie_id AND t.id=ci.movie_id AND ci.role_id=CI_ROLE_ID AND mi.info_type_id=MI_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const CI_ROLE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMiMcCi> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<T_PRODUCTION_YEAR_GT, T_PRODUCTION_YEAR_LT>(db));
    inputs.push(scan_1::<MI_INFO_TYPE_ID>(db));
    inputs.push(scan_2(db));
    inputs.push(scan_3::<CI_ROLE_ID>(db));
    let plan = build_plan(&inputs);
    let mut position = 0;
    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &plan, &mut position) {
        emit_0(&groups, &mut res);
    }
    res
}

fn scan_0<const T_PRODUCTION_YEAR_GT: i32, const T_PRODUCTION_YEAR_LT: i32>(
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

fn scan_1<const MI_INFO_TYPE_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mi_rows = Vec::new();
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if mi.info_type_id == MI_INFO_TYPE_ID {
            mi_rows.push((mi.movie_id, mi.id));
        }
    }
    mi_rows
}

fn scan_2(db: &Db) -> Vec<(i32, i32)> {
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        mc_rows.push((mc.movie_id, mc.id));
    }
    mc_rows
}

fn scan_3<const CI_ROLE_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if ci.role_id == CI_ROLE_ID {
            ci_rows.push((ci.movie_id, ci.id));
        }
    }
    ci_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowTMiMcCi>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowTMiMcCi>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowTMiMcCi>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        emit_3(groups, id_0, id_1, id_2, res);
    }
}

#[inline]
fn emit_3(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, id_2: i32, res: &mut Vec<RowTMiMcCi>) {
    for position in 0..groups[3].len() {
        let id_3 = groups[3][position];
        res.push(RowTMiMcCi {
            t_id: id_0,
            mi_id: id_1,
            mc_id: id_2,
            ci_id: id_3,
        });
    }
}

// Query 48: CI_ROLE_ID=2, MI_INFO_TYPE_ID=16, T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2009.
pub fn q48(db: &Db) -> Vec<RowTMiMcCi> {
    query::<2, 16, 2005, 2009>(db)
}
