// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowTMkMcMi};

/*
SELECT t.id, mk.id, mc.id, mi.id FROM title t,movie_keyword mk,movie_companies mc,movie_info mi
    WHERE t.id=mk.movie_id AND t.id=mc.movie_id AND t.id=mi.movie_id AND mk.keyword_id=MK_KEYWORD_ID AND mc.company_type_id=MC_COMPANY_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<
    const MK_KEYWORD_ID: i32,
    const MC_COMPANY_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMkMcMi> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<T_PRODUCTION_YEAR_GT, T_PRODUCTION_YEAR_LT>(db));
    inputs.push(scan_1::<MK_KEYWORD_ID>(db));
    inputs.push(scan_2::<MC_COMPANY_TYPE_ID>(db));
    inputs.push(scan_3(db));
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

fn scan_1<const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if mk.keyword_id == MK_KEYWORD_ID {
            mk_rows.push((mk.movie_id, mk.id));
        }
    }
    mk_rows
}

fn scan_2<const MC_COMPANY_TYPE_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if mc.company_type_id == MC_COMPANY_TYPE_ID {
            mc_rows.push((mc.movie_id, mc.id));
        }
    }
    mc_rows
}

fn scan_3(db: &Db) -> Vec<(i32, i32)> {
    let mut mi_rows = Vec::new();
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        mi_rows.push((mi.movie_id, mi.id));
    }
    mi_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowTMkMcMi>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowTMkMcMi>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowTMkMcMi>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        emit_3(groups, id_0, id_1, id_2, res);
    }
}

#[inline]
fn emit_3(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, id_2: i32, res: &mut Vec<RowTMkMcMi>) {
    for position in 0..groups[3].len() {
        let id_3 = groups[3][position];
        res.push(RowTMkMcMi {
            t_id: id_0,
            mk_id: id_1,
            mc_id: id_2,
            mi_id: id_3,
        });
    }
}

// Query 53: MK_KEYWORD_ID=398, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=1950, T_PRODUCTION_YEAR_LT=2000.
pub fn q53(db: &Db) -> Vec<RowTMkMcMi> {
    query::<398, 2, 1950, 2000>(db)
}

// Query 54: MK_KEYWORD_ID=398, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=2000, T_PRODUCTION_YEAR_LT=2010.
pub fn q54(db: &Db) -> Vec<RowTMkMcMi> {
    query::<398, 2, 2000, 2010>(db)
}

// Query 55: MK_KEYWORD_ID=398, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=1950, T_PRODUCTION_YEAR_LT=2010.
pub fn q55(db: &Db) -> Vec<RowTMkMcMi> {
    query::<398, 2, 1950, 2010>(db)
}
