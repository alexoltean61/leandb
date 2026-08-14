use crate::schema::{Db, MovieKeyword, RowTMkMc, Title};

/*
SELECT t.id, mk.id, mc.id FROM title t,movie_keyword mk,movie_companies mc
    WHERE t.id=mk.movie_id AND t.id=mc.movie_id AND mk.keyword_id=MK_KEYWORD_ID AND mc.company_type_id=MC_COMPANY_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
pub fn query<
    const MK_KEYWORD_ID: i32,
    const MC_COMPANY_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMkMc> {
    let mut res: Vec<RowTMkMc> = Vec::new();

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
    res: &mut Vec<RowTMkMc>,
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
    res: &mut Vec<RowTMkMc>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id && mc.company_type_id == MC_COMPANY_TYPE_ID {
            res.push(RowTMkMc {
                t_id: t.id,
                mk_id: mk.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 31: MK_KEYWORD_ID=398, MC_COMPANY_TYPE_ID=2, T_PRODUCTION_YEAR_GT=1950, T_PRODUCTION_YEAR_LT=2000.
pub fn q31(db: &Db) -> Vec<RowTMkMc> {
    query::<398, 2, 1950, 2000>(db)
}
