// JOB-light hash-join implementation.
use super::join::{build_plan, next_group};
use super::schema::{Db, RowCiTMkMc};

/*
SELECT ci.id, t.id, mk.id, mc.id FROM cast_info ci,title t,movie_keyword mk,movie_companies mc
    WHERE t.id=ci.movie_id AND t.id=mk.movie_id AND t.id=mc.movie_id AND mk.keyword_id=MK_KEYWORD_ID;
*/
/// Hash-join counterpart: filter/project, build smaller inputs, probe the largest.
/// Preserves duplicate multiplicities; output order can differ from nested-loop.
pub fn query<const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<RowCiTMkMc> {
    let mut inputs = Vec::new();
    inputs.push(scan_0(db));
    inputs.push(scan_1(db));
    inputs.push(scan_2::<MK_KEYWORD_ID>(db));
    inputs.push(scan_3(db));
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

fn scan_1(db: &Db) -> Vec<(i32, i32)> {
    let mut t_rows = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        t_rows.push((t.id, t.id));
    }
    t_rows
}

fn scan_2<const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<(i32, i32)> {
    let mut mk_rows = Vec::new();
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if mk.keyword_id == MK_KEYWORD_ID {
            mk_rows.push((mk.movie_id, mk.id));
        }
    }
    mk_rows
}

fn scan_3(db: &Db) -> Vec<(i32, i32)> {
    let mut mc_rows = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        mc_rows.push((mc.movie_id, mc.id));
    }
    mc_rows
}

#[inline]
fn emit_0(groups: &Vec<Vec<i32>>, res: &mut Vec<RowCiTMkMc>) {
    for position in 0..groups[0].len() {
        let id_0 = groups[0][position];
        emit_1(groups, id_0, res);
    }
}

#[inline]
fn emit_1(groups: &Vec<Vec<i32>>, id_0: i32, res: &mut Vec<RowCiTMkMc>) {
    for position in 0..groups[1].len() {
        let id_1 = groups[1][position];
        emit_2(groups, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, res: &mut Vec<RowCiTMkMc>) {
    for position in 0..groups[2].len() {
        let id_2 = groups[2][position];
        emit_3(groups, id_0, id_1, id_2, res);
    }
}

#[inline]
fn emit_3(groups: &Vec<Vec<i32>>, id_0: i32, id_1: i32, id_2: i32, res: &mut Vec<RowCiTMkMc>) {
    for position in 0..groups[3].len() {
        let id_3 = groups[3][position];
        res.push(RowCiTMkMc {
            ci_id: id_0,
            t_id: id_1,
            mk_id: id_2,
            mc_id: id_3,
        });
    }
}

// Query 44: MK_KEYWORD_ID=117.
pub fn q44(db: &Db) -> Vec<RowCiTMkMc> {
    query::<117>(db)
}
