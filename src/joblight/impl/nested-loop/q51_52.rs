use crate::schema::{CastInfo, Db, RowTCiMk, Title};

/*
SELECT t.id, ci.id, mk.id FROM title t,cast_info ci,movie_keyword mk
    WHERE t.id=mk.movie_id AND t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.kind_id=T_KIND_ID;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const T_KIND_ID: i32>(db: &Db) -> Vec<RowTCiMk> {
    let mut res: Vec<RowTCiMk> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.kind_id == T_KIND_ID {
            join_ci(db, t, &mut res);
        }
    }

    res
}

// Rows of `cast_info` that join with the rows bound so far.
pub fn join_ci(db: &Db, t: &Title, res: &mut Vec<RowTCiMk>) {
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if t.id == ci.movie_id {
            join_mk(db, t, ci, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(db: &Db, t: &Title, ci: &CastInfo, res: &mut Vec<RowTCiMk>) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            res.push(RowTCiMk {
                t_id: t.id,
                ci_id: ci.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 51: T_PRODUCTION_YEAR_GT=1950, T_KIND_ID=1.
pub fn q51(db: &Db) -> Vec<RowTCiMk> {
    query::<1950, 1>(db)
}

// Query 52: T_PRODUCTION_YEAR_GT=2000, T_KIND_ID=1.
pub fn q52(db: &Db) -> Vec<RowTCiMk> {
    query::<2000, 1>(db)
}
