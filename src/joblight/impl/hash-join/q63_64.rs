// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowTCiMkMiIdx};

/*
SELECT t.id, ci.id, mk.id, mi_idx.id FROM title t,cast_info ci,movie_keyword mk,movie_info_idx mi_idx
    WHERE t.id=mk.movie_id AND t.id=ci.movie_id AND t.id=mi_idx.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.kind_id=T_KIND_ID AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const T_PRODUCTION_YEAR_GT: i32,
    const T_KIND_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
>(
    db: &Db,
) -> Vec<RowTCiMkMiIdx> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<T_PRODUCTION_YEAR_GT, T_KIND_ID>(db));
    inputs.push(scan_1(db));
    inputs.push(scan_2(db));
    inputs.push(scan_3::<MI_IDX_INFO_TYPE_ID>(db));
    let plan = build_plan(&inputs);
    let mut position = 0;
    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &plan, &mut position) {
        emit_0(&groups, &mut res);
    }
    res
}

fn scan_0<const T_PRODUCTION_YEAR_GT: i32, const T_KIND_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.kind_id == T_KIND_ID {
            t_rows.push((t.id, t.id));
        }
    }
    t_rows
}

fn scan_1(db: &Db) -> Vec<(i32, i32)> {
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        ci_rows.push((ci.movie_id, ci.id));
    }
    ci_rows
}

fn scan_2(db: &Db) -> Vec<(i32, i32)> {
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        mk_rows.push((mk.movie_id, mk.id));
    }
    mk_rows
}

fn scan_3<const MI_IDX_INFO_TYPE_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mi_idx_rows = Vec::new();
    for i in 0..db.movie_info_idxs.len() {
        let mi_idx = &db.movie_info_idxs[i];
        if mi_idx.info_type_id == MI_IDX_INFO_TYPE_ID {
            mi_idx_rows.push((mi_idx.movie_id, mi_idx.id));
        }
    }
    mi_idx_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowTCiMkMiIdx>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowTCiMkMiIdx>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowTCiMkMiIdx>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        emit_3(groups, id_0, id_1, id_2, res);
    }
}

#[inline]
fn emit_3(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, id_2: i32, res: &mut Vec<RowTCiMkMiIdx>) {
    for position in 0..groups[3].len() {
        let id_3 = groups[3][position];
        res.push(RowTCiMkMiIdx {
            t_id: id_0,
            ci_id: id_1,
            mk_id: id_2,
            mi_idx_id: id_3,
        });
    }
}

// Query 63: T_PRODUCTION_YEAR_GT=2000, T_KIND_ID=1, MI_IDX_INFO_TYPE_ID=101.
pub fn q63(db: &Db) -> Vec<RowTCiMkMiIdx> {
    query::<2000, 1, 101>(db)
}

// Query 64: T_PRODUCTION_YEAR_GT=2005, T_KIND_ID=1, MI_IDX_INFO_TYPE_ID=101.
pub fn q64(db: &Db) -> Vec<RowTCiMkMiIdx> {
    query::<2005, 1, 101>(db)
}
