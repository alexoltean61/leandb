use crate::schema::{Db, MovieKeyword, RowMkTCi, Title};

/*
SELECT mk.id, t.id, ci.id FROM movie_keyword mk,title t,cast_info ci
    WHERE t.id=mk.movie_id AND t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<RowMkTCi> {
    let mut res: Vec<RowMkTCi> = Vec::new();

    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        join_t::<{ T_PRODUCTION_YEAR_GT }>(db, mk, &mut res);
    }

    res
}

// Rows of `title` that join with the rows bound so far.
pub fn join_t<const T_PRODUCTION_YEAR_GT: i32>(
    db: &Db,
    mk: &MovieKeyword,
    res: &mut Vec<RowMkTCi>,
) {
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.id == mk.movie_id && t.production_year > T_PRODUCTION_YEAR_GT {
            join_ci(db, mk, t, res);
        }
    }
}

// Rows of `cast_info` that join with the rows bound so far.
pub fn join_ci(db: &Db, mk: &MovieKeyword, t: &Title, res: &mut Vec<RowMkTCi>) {
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if t.id == ci.movie_id {
            res.push(RowMkTCi {
                mk_id: mk.id,
                t_id: t.id,
                ci_id: ci.id,
            });
        }
    }
}

// Query 16: T_PRODUCTION_YEAR_GT=2014.
pub fn q16(db: &Db) -> Vec<RowMkTCi> {
    query::<2014>(db)
}

// Query 19: T_PRODUCTION_YEAR_GT=2000.
pub fn q19(db: &Db) -> Vec<RowMkTCi> {
    query::<2000>(db)
}
