use crate::schema::{Db, MovieCompanies, MovieInfo, RowTMiMcMk, Title};

/*
SELECT t.id, mi.id, mc.id, mk.id FROM title t,movie_info mi,movie_companies mc,movie_keyword mk
    WHERE t.id=mi.movie_id AND t.id=mk.movie_id AND t.id=mc.movie_id AND mi.info_type_id=MI_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
pub fn query<
    const MI_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMiMcMk> {
    let mut res: Vec<RowTMiMcMk> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.production_year < T_PRODUCTION_YEAR_LT {
            join_mi::<{ MI_INFO_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<const MI_INFO_TYPE_ID: i32>(db: &Db, t: &Title, res: &mut Vec<RowTMiMcMk>) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id && mi.info_type_id == MI_INFO_TYPE_ID {
            join_mc(db, t, mi, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc(db: &Db, t: &Title, mi: &MovieInfo, res: &mut Vec<RowTMiMcMk>) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id {
            join_mk(db, t, mi, mc, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(db: &Db, t: &Title, mi: &MovieInfo, mc: &MovieCompanies, res: &mut Vec<RowTMiMcMk>) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            res.push(RowTMiMcMk {
                t_id: t.id,
                mi_id: mi.id,
                mc_id: mc.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 42: MI_INFO_TYPE_ID=16, T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2010.
pub fn q42(db: &Db) -> Vec<RowTMiMcMk> {
    query::<16, 2005, 2010>(db)
}
