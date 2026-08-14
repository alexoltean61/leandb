// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowMkTCi};

/*
SELECT mk.id, t.id, ci.id FROM movie_keyword mk,title t,cast_info ci
    WHERE t.id=mk.movie_id AND t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND mk.keyword_id=MK_KEYWORD_ID;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<RowMkTCi> {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<MK_KEYWORD_ID>(db));
    inputs.push(scan_1::<T_PRODUCTION_YEAR_GT>(db));
    inputs.push(scan_2(db));
    let plan = build_plan(&inputs);
    let mut position = 0;
    let mut res = Vec::new();
    while let Some(groups) = next_group(&inputs, &plan, &mut position) {
        emit_0(&groups, &mut res);
    }
    res
}

fn scan_0<const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if mk.keyword_id == MK_KEYWORD_ID {
            mk_rows.push((mk.movie_id, mk.id));
        }
    }
    mk_rows
}

fn scan_1<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            t_rows.push((t.id, t.id));
        }
    }
    t_rows
}

fn scan_2(db: &Db) -> Vec<(i32, i32)> {
    let mut ci_rows = Vec::new();
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        ci_rows.push((ci.movie_id, ci.id));
    }
    ci_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowMkTCi>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowMkTCi>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowMkTCi>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        res.push(RowMkTCi {
            mk_id: id_0,
            t_id: id_1,
            ci_id: id_2,
        });
    }
}

// Query 15: T_PRODUCTION_YEAR_GT=2010, MK_KEYWORD_ID=8200.
pub fn q15(db: &Db) -> Vec<RowMkTCi> {
    query::<2010, 8200>(db)
}

// Query 17: T_PRODUCTION_YEAR_GT=2014, MK_KEYWORD_ID=8200.
pub fn q17(db: &Db) -> Vec<RowMkTCi> {
    query::<2014, 8200>(db)
}

// Query 18: T_PRODUCTION_YEAR_GT=2000, MK_KEYWORD_ID=8200.
pub fn q18(db: &Db) -> Vec<RowMkTCi> {
    query::<2000, 8200>(db)
}
