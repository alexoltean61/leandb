use crate::schema::{CastInfo, Db, RowCiT};

/*
SELECT ci.id, t.id FROM cast_info ci,title t
    WHERE t.id=ci.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const T_PRODUCTION_YEAR_LT: i32>(
    db: &Db,
) -> Vec<RowCiT> {
    let mut res: Vec<RowCiT> = Vec::new();

    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        join_t::<{ T_PRODUCTION_YEAR_GT }, { T_PRODUCTION_YEAR_LT }>(db, ci, &mut res);
    }

    res
}

// Rows of `title` that join with the rows bound so far.
pub fn join_t<const T_PRODUCTION_YEAR_GT: i32, const T_PRODUCTION_YEAR_LT: i32>(
    db: &Db,
    ci: &CastInfo,
    res: &mut Vec<RowCiT>,
) {
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.id == ci.movie_id
            && t.production_year > T_PRODUCTION_YEAR_GT
            && t.production_year < T_PRODUCTION_YEAR_LT
        {
            res.push(RowCiT {
                ci_id: ci.id,
                t_id: t.id,
            });
        }
    }
}

// Query 20: T_PRODUCTION_YEAR_GT=1980, T_PRODUCTION_YEAR_LT=1995.
pub fn q20(db: &Db) -> Vec<RowCiT> {
    query::<1980, 1995>(db)
}

// Query 21: T_PRODUCTION_YEAR_GT=1980, T_PRODUCTION_YEAR_LT=1984.
pub fn q21(db: &Db) -> Vec<RowCiT> {
    query::<1980, 1984>(db)
}

// Query 22: T_PRODUCTION_YEAR_GT=1980, T_PRODUCTION_YEAR_LT=2010.
pub fn q22(db: &Db) -> Vec<RowCiT> {
    query::<1980, 2010>(db)
}
