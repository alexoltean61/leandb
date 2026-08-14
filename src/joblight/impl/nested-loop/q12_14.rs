use crate::schema::{Db, MovieInfo, RowTMiMc, Title};

/*
SELECT t.id, mi.id, mc.id FROM title t,movie_info mi,movie_companies mc
    WHERE t.id=mi.movie_id AND t.id=mc.movie_id AND t.production_year>T_PRODUCTION_YEAR_GT AND mc.company_type_id=MC_COMPANY_TYPE_ID;
*/
pub fn query<const T_PRODUCTION_YEAR_GT: i32, const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
) -> Vec<RowTMiMc> {
    let mut res: Vec<RowTMiMc> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            join_mi::<{ MC_COMPANY_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<const MC_COMPANY_TYPE_ID: i32>(db: &Db, t: &Title, res: &mut Vec<RowTMiMc>) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id {
            join_mc::<{ MC_COMPANY_TYPE_ID }>(db, t, mi, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc<const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    res: &mut Vec<RowTMiMc>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id && mc.company_type_id == MC_COMPANY_TYPE_ID {
            res.push(RowTMiMc {
                t_id: t.id,
                mi_id: mi.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 12: T_PRODUCTION_YEAR_GT=2005, MC_COMPANY_TYPE_ID=2.
pub fn q12(db: &Db) -> Vec<RowTMiMc> {
    query::<2005, 2>(db)
}

// Query 13: T_PRODUCTION_YEAR_GT=2010, MC_COMPANY_TYPE_ID=2.
pub fn q13(db: &Db) -> Vec<RowTMiMc> {
    query::<2010, 2>(db)
}

// Query 14: T_PRODUCTION_YEAR_GT=1990, MC_COMPANY_TYPE_ID=2.
pub fn q14(db: &Db) -> Vec<RowTMiMc> {
    query::<1990, 2>(db)
}
