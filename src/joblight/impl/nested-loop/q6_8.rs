use crate::schema::{Db, MovieInfo, RowTMiMk, Title};

/*
SELECT t.id, mi.id, mk.id FROM title t,movie_info mi,movie_keyword mk
    WHERE t.id=mi.movie_id AND t.id=mk.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32>(db: &Db) -> Vec<RowTMiMk> {
    let mut res: Vec<RowTMiMk> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            join_mi(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi(db: &Db, t: &Title, res: &mut Vec<RowTMiMk>) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id {
            join_mk(db, t, mi, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(db: &Db, t: &Title, mi: &MovieInfo, res: &mut Vec<RowTMiMk>) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            res.push(RowTMiMk {
                t_id: t.id,
                mi_id: mi.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 6: T_PRODUCTION_YEAR_GT=2005.
pub fn q6(db: &Db) -> Vec<RowTMiMk> {
    query::<2005>(db)
}

// Query 7: T_PRODUCTION_YEAR_GT=2010.
pub fn q7(db: &Db) -> Vec<RowTMiMk> {
    query::<2010>(db)
}

// Query 8: T_PRODUCTION_YEAR_GT=1990.
pub fn q8(db: &Db) -> Vec<RowTMiMk> {
    query::<1990>(db)
}
