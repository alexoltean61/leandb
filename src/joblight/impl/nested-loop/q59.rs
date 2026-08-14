use crate::schema::{CastInfo, Db, MovieCompanies, MovieInfo, RowTMiMcCiMk, Title};

/*
SELECT t.id, mi.id, mc.id, ci.id, mk.id FROM title t,movie_info mi,movie_companies mc,cast_info ci,movie_keyword mk
    WHERE t.id=mi.movie_id AND t.id=mc.movie_id AND t.id=ci.movie_id AND t.id=mk.movie_id AND ci.role_id=CI_ROLE_ID AND mi.info_type_id=MI_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND mc.company_id=MC_COMPANY_ID;
*/
pub fn query<
    const CI_ROLE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const MC_COMPANY_ID: i32,
>(
    db: &Db,
) -> Vec<RowTMiMcCiMk> {
    let mut res: Vec<RowTMiMcCiMk> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT {
            join_mi::<{ CI_ROLE_ID }, { MI_INFO_TYPE_ID }, { MC_COMPANY_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<const CI_ROLE_ID: i32, const MI_INFO_TYPE_ID: i32, const MC_COMPANY_ID: i32>(
    db: &Db,
    t: &Title,
    res: &mut Vec<RowTMiMcCiMk>,
) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id && mi.info_type_id == MI_INFO_TYPE_ID {
            join_mc::<{ CI_ROLE_ID }, { MC_COMPANY_ID }>(db, t, mi, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc<const CI_ROLE_ID: i32, const MC_COMPANY_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    res: &mut Vec<RowTMiMcCiMk>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id && mc.company_id == MC_COMPANY_ID {
            join_ci::<{ CI_ROLE_ID }>(db, t, mi, mc, res);
        }
    }
}

// Rows of `cast_info` that join with the rows bound so far.
pub fn join_ci<const CI_ROLE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mc: &MovieCompanies,
    res: &mut Vec<RowTMiMcCiMk>,
) {
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if t.id == ci.movie_id && ci.role_id == CI_ROLE_ID {
            join_mk(db, t, mi, mc, ci, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    mc: &MovieCompanies,
    ci: &CastInfo,
    res: &mut Vec<RowTMiMcCiMk>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id {
            res.push(RowTMiMcCiMk {
                t_id: t.id,
                mi_id: mi.id,
                mc_id: mc.id,
                ci_id: ci.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 59: CI_ROLE_ID=2, MI_INFO_TYPE_ID=16, T_PRODUCTION_YEAR_GT=2010, MC_COMPANY_ID=22956.
pub fn q59(db: &Db) -> Vec<RowTMiMcCiMk> {
    query::<2, 16, 2010, 22956>(db)
}
