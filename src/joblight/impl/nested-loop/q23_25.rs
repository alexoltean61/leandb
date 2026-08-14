use crate::schema::{CastInfo, Db, RowCiTMc, Title};

/*
SELECT ci.id, t.id, mc.id FROM cast_info ci,title t,movie_companies mc
    WHERE t.id=ci.movie_id AND t.id=mc.movie_id AND ci.role_id=CI_ROLE_ID;
*/
pub fn query<const CI_ROLE_ID: i32>(db: &Db) -> Vec<RowCiTMc> {
    let mut res: Vec<RowCiTMc> = Vec::new();

    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if ci.role_id == CI_ROLE_ID {
            join_t(db, ci, &mut res);
        }
    }

    res
}

// Rows of `title` that join with the rows bound so far.
pub fn join_t(db: &Db, ci: &CastInfo, res: &mut Vec<RowCiTMc>) {
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.id == ci.movie_id {
            join_mc(db, ci, t, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc(db: &Db, ci: &CastInfo, t: &Title, res: &mut Vec<RowCiTMc>) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id {
            res.push(RowCiTMc {
                ci_id: ci.id,
                t_id: t.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 23: CI_ROLE_ID=2.
pub fn q23(db: &Db) -> Vec<RowCiTMc> {
    query::<2>(db)
}

// Query 24: CI_ROLE_ID=4.
pub fn q24(db: &Db) -> Vec<RowCiTMc> {
    query::<4>(db)
}

// Query 25: CI_ROLE_ID=7.
pub fn q25(db: &Db) -> Vec<RowCiTMc> {
    query::<7>(db)
}
