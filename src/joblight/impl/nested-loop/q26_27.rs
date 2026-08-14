use crate::schema::{CastInfo, Db, RowCiTMc, Title};

/*
SELECT ci.id, t.id, mc.id FROM cast_info ci,title t,movie_companies mc
    WHERE t.id=ci.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT AND ci.role_id=CI_ROLE_ID;
*/
pub fn query<
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
    const CI_ROLE_ID: i32,
>(
    db: &Db,
) -> Vec<RowCiTMc> {
    let mut res: Vec<RowCiTMc> = Vec::new();

    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if ci.role_id == CI_ROLE_ID {
            join_t::<{ T_PRODUCTION_YEAR_GT }, { T_PRODUCTION_YEAR_LT }>(db, ci, &mut res);
        }
    }

    res
}

// Rows of `title` that join with the rows bound so far.
pub fn join_t<const T_PRODUCTION_YEAR_GT: i32, const T_PRODUCTION_YEAR_LT: i32>(
    db: &Db,
    ci: &CastInfo,
    res: &mut Vec<RowCiTMc>,
) {
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.id == ci.movie_id
            && t.production_year > T_PRODUCTION_YEAR_GT
            && t.production_year < T_PRODUCTION_YEAR_LT
        {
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

// Query 26: T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2015, CI_ROLE_ID=2.
pub fn q26(db: &Db) -> Vec<RowCiTMc> {
    query::<2005, 2015, 2>(db)
}

// Query 27: T_PRODUCTION_YEAR_GT=2007, T_PRODUCTION_YEAR_LT=2010, CI_ROLE_ID=2.
pub fn q27(db: &Db) -> Vec<RowCiTMc> {
    query::<2007, 2010, 2>(db)
}
