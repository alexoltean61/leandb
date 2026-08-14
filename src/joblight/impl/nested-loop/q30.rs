use crate::schema::{CastInfo, Db, RowTCiMc, Title};

/*
SELECT t.id, ci.id, mc.id FROM title t,cast_info ci,movie_companies mc
    WHERE t.id=mc.movie_id AND t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<RowTCiMc> {
    let mut res: Vec<RowTCiMc> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            join_ci(db, t, &mut res);
        }
    }

    res
}

// Rows of `cast_info` that join with the rows bound so far.
pub fn join_ci(db: &Db, t: &Title, res: &mut Vec<RowTCiMc>) {
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if t.id == ci.movie_id {
            join_mc(db, t, ci, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc(db: &Db, t: &Title, ci: &CastInfo, res: &mut Vec<RowTCiMc>) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id {
            res.push(RowTCiMc {
                t_id: t.id,
                ci_id: ci.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 30: T_PRODUCTION_YEAR_GT=1990.
pub fn q30(db: &Db) -> Vec<RowTCiMc> {
    query::<1990>(db)
}
