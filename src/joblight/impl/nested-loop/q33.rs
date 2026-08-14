use crate::schema::{Db, MovieKeyword, RowTMkMc, Title};

/*
SELECT t.id, mk.id, mc.id FROM title t,movie_keyword mk,movie_companies mc
    WHERE t.id=mk.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<RowTMkMc> {
    let mut res: Vec<RowTMkMc> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            join_mk(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(db: &Db, t: &Title, res: &mut Vec<RowTMkMc>) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            join_mc(db, t, mk, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc(db: &Db, t: &Title, mk: &MovieKeyword, res: &mut Vec<RowTMkMc>) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id {
            res.push(RowTMkMc {
                t_id: t.id,
                mk_id: mk.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 33: T_PRODUCTION_YEAR_GT=1950.
pub fn q33(db: &Db) -> Vec<RowTMkMc> {
    query::<1950>(db)
}
