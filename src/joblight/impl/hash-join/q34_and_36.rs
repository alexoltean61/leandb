// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowTMiMiIdxMc};

/*
SELECT t.id, mi.id, mi_idx.id, mc.id FROM title t,movie_info mi,movie_info_idx mi_idx,movie_companies mc
    WHERE t.id=mi.movie_id AND t.id=mi_idx.movie_id AND t.id=mc.movie_id AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND mi.info_type_id=MI_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT AND mc.company_type_id=MC_COMPANY_TYPE_ID;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const MI_IDX_INFO_TYPE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
    const MC_COMPANY_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTMiMiIdxMc> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<T_PRODUCTION_YEAR_GT, T_PRODUCTION_YEAR_LT>(db));
    inputs.push(scan_1::<MI_INFO_TYPE_ID>(db));
    inputs.push(scan_2::<MI_IDX_INFO_TYPE_ID>(db));
    inputs.push(scan_3::<MC_COMPANY_TYPE_ID>(db));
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

fn scan_2<const MI_IDX_INFO_TYPE_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mi_idx_rows = Vec::new();
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            mi_idx_rows.push((mi_idx.movie_id, mi_idx.id));
        }
    }
    mi_idx_rows
}

fn scan_3<const MC_COMPANY_TYPE_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if mc.company_type_id == MC_COMPANY_TYPE_ID {
            mc_rows.push((mc.movie_id, mc.id));
        }
    }
    mc_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowTMiMiIdxMc>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowTMiMiIdxMc>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowTMiMiIdxMc>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        emit_3(groups, id_0, id_1, id_2, res);
    }
}

#[inline]
fn emit_3(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, id_2: i32, res: &mut Vec<RowTMiMiIdxMc>) {
    for position in 0..groups[3].len() {
        let id_3 = groups[3][position];
        res.push(RowTMiMiIdxMc {
            t_id: id_0,
            mi_id: id_1,
            mi_idx_id: id_2,
            mc_id: id_3,
        });
    }
}

// Query 34: MI_IDX_INFO_TYPE_ID=101, MI_INFO_TYPE_ID=3, T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2008, MC_COMPANY_TYPE_ID=2.
pub fn q34(db: &Db) -> Vec<RowTMiMiIdxMc> {
    query::<101, 3, 2005, 2008, 2>(db)
}

// Query 36: MI_IDX_INFO_TYPE_ID=101, MI_INFO_TYPE_ID=3, T_PRODUCTION_YEAR_GT=2000, T_PRODUCTION_YEAR_LT=2010, MC_COMPANY_TYPE_ID=2.
pub fn q36(db: &Db) -> Vec<RowTMiMiIdxMc> {
    query::<101, 3, 2000, 2010, 2>(db)
}
