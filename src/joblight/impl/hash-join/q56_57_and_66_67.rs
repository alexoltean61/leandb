// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowTMiMiIdxMkMc};

/*
SELECT t.id, mi.id, mi_idx.id, mk.id, mc.id FROM title t,movie_info mi,movie_info_idx mi_idx,movie_keyword mk,movie_companies mc
    WHERE t.id=mi.movie_id AND t.id=mk.movie_id AND t.id=mi_idx.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND mi.info_type_id=MI_INFO_TYPE_ID AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const T_PRODUCTION_YEAR_GT: i32,
    const MI_INFO_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTMiMiIdxMkMc> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<T_PRODUCTION_YEAR_GT>(db));
    inputs.push(scan_1::<MI_INFO_TYPE_ID>(db));
    inputs.push(scan_2::<MI_IDX_INFO_TYPE_ID>(db));
    inputs.push(scan_3(db));
    inputs.push(scan_4(db));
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

fn scan_3(db: &Db) -> Vec<(i32, i32)> {
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        mk_rows.push((mk.movie_id, mk.id));
    }
    mk_rows
}

fn scan_4(db: &Db) -> Vec<(i32, i32)> {
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        mc_rows.push((mc.movie_id, mc.id));
    }
    mc_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowTMiMiIdxMkMc>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowTMiMiIdxMkMc>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowTMiMiIdxMkMc>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        emit_3(groups, id_0, id_1, id_2, res);
    }
}

#[inline]
fn emit_3(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, id_2: i32, res: &mut Vec<RowTMiMiIdxMkMc>) {
    for position in 0..groups[3].len() {
        let id_3 = groups[3][position];
        emit_4(groups, id_0, id_1, id_2, id_3, res);
    }
}

#[inline]
fn emit_4(
    groups: &Vec<Vec<i32>>,
    id_0: i32,
    id_1: i32,
    id_2: i32,
    id_3: i32,
    res: &mut Vec<RowTMiMiIdxMkMc>,
) {
    for position in 0..groups[4].len() {
        let id_4 = groups[4][position];
        res.push(RowTMiMiIdxMkMc {
            t_id: id_0,
            mi_id: id_1,
            mi_idx_id: id_2,
            mk_id: id_3,
            mc_id: id_4,
        });
    }
}

// Query 56: T_PRODUCTION_YEAR_GT=2008, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q56(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2008, 8, 101>(db)
}

// Query 57: T_PRODUCTION_YEAR_GT=2009, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q57(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2009, 8, 101>(db)
}

// Query 66: T_PRODUCTION_YEAR_GT=2000, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q66(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2000, 8, 101>(db)
}

// Query 67: T_PRODUCTION_YEAR_GT=2005, MI_INFO_TYPE_ID=8, MI_IDX_INFO_TYPE_ID=101.
pub fn q67(db: &Db) -> Vec<RowTMiMiIdxMkMc> {
    query::<2005, 8, 101>(db)
}
