use crate::schema::{Db, MovieCompanies, MovieKeyword, RowTMkMcMi, Title};

/*
SELECT t.id, mk.id, mc.id, mi.id FROM title t,movie_keyword mk,movie_companies mc,movie_info mi
    WHERE t.id=mk.movie_id AND t.id=mc.movie_id AND t.id=mi.movie_id AND mk.keyword_id=MK_KEYWORD_ID AND mc.company_type_id=MC_COMPANY_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
pub fn query<
    const MK_KEYWORD_ID: i32,
    const MC_COMPANY_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMkMcMi> {
    let mut res: Vec<RowTMkMcMi> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.production_year < T_PRODUCTION_YEAR_LT {
            join_mk::<{ MK_KEYWORD_ID }, { MC_COMPANY_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk<const MK_KEYWORD_ID: i32, const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    res: &mut Vec<RowTMkMcMi>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id && mk.keyword_id == MK_KEYWORD_ID {
            join_mc::<{ MC_COMPANY_TYPE_ID }>(db, t, mk, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc<const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    mk: &MovieKeyword,
    res: &mut Vec<RowTMkMcMi>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id && mc.company_type_id == MC_COMPANY_TYPE_ID {
            join_mi(db, t, mk, mc, res);
        }
    }
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi(
    db: &Db,
    t: &Title,
    mk: &MovieKeyword,
    mc: &MovieCompanies,
    res: &mut Vec<RowTMkMcMi>,
) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id {
            res.push(RowTMkMcMi {
                t_id: t.id,
                mk_id: mk.id,
                mc_id: mc.id,
                mi_id: mi.id,
            });
        }
    }
}

// Query 53: MK_KEYWORD_ID=398, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=1950, T_PRODUCTION_YEAR_LT=2000.
pub fn q53(db: &Db) -> Vec<RowTMkMcMi> {
    query::<398, 2, 1950, 2000>(db)
}

// Query 54: MK_KEYWORD_ID=398, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=2000, T_PRODUCTION_YEAR_LT=2010.
pub fn q54(db: &Db) -> Vec<RowTMkMcMi> {
    query::<398, 2, 2000, 2010>(db)
}

// Query 55: MK_KEYWORD_ID=398, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=1950, T_PRODUCTION_YEAR_LT=2010.
pub fn q55(db: &Db) -> Vec<RowTMkMcMi> {
    query::<398, 2, 1950, 2010>(db)
}
