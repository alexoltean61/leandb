// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowMcTMiIdx};

/*
SELECT mc.id, t.id, mi_idx.id FROM movie_companies mc,title t,movie_info_idx mi_idx
    WHERE t.id=mc.movie_id AND t.id=mi_idx.movie_id AND mi_idx.info_type_id=MI_IDX_INFO_TYPE_ID AND mc.company_type_id=MC_COMPANY_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const MI_IDX_INFO_TYPE_ID: i32,
    const MC_COMPANY_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowMcTMiIdx> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<MC_COMPANY_TYPE_ID>(db));
    inputs.push(scan_1::<T_PRODUCTION_YEAR_GT, T_PRODUCTION_YEAR_LT>(db));
    inputs.push(scan_2::<MI_IDX_INFO_TYPE_ID>(db));
    let plan = build_plan(&inputs);
    let mut position = 0;
    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &plan, &mut position) {
        emit_0(&groups, &mut res);
    }
    res
}

fn scan_0<const MC_COMPANY_TYPE_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if mc.company_type_id == MC_COMPANY_TYPE_ID {
            mc_rows.push((mc.movie_id, mc.id));
        }
    }
    mc_rows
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

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowMcTMiIdx>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowMcTMiIdx>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowMcTMiIdx>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        res.push(RowMcTMiIdx {
            mc_id: id_0,
            t_id: id_1,
            mi_idx_id: id_2,
        });
    }
}

// Query 2: MI_IDX_INFO_TYPE_ID=113, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2010.
pub fn q2(db: &Db) -> Vec<RowMcTMiIdx> {
    query::<113, 2, 2005, 2010>(db)
}
