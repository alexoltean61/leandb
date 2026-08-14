use crate::schema::{Db, MovieCompanies, MovieInfo, RowTMiMcCi, Title};

/*
SELECT t.id, mi.id, mc.id, ci.id FROM title t,movie_info mi,movie_companies mc,cast_info ci
    WHERE t.id=mi.movie_id AND t.id=mc.movie_id AND t.id=ci.movie_id AND ci.role_id=CI_ROLE_ID AND mi.info_type_id=MI_INFO_TYPE_ID AND t.production_year>T_PRODUCTION_YEAR_GT AND t.production_year<T_PRODUCTION_YEAR_LT;
*/
pub fn query<
    const CI_ROLE_ID: i32,
    const MI_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMiMcCi> {
    let mut res: Vec<RowTMiMcCi> = Vec::new();

    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > T_PRODUCTION_YEAR_GT && t.production_year < T_PRODUCTION_YEAR_LT {
            join_mi::<{ CI_ROLE_ID }, { MI_INFO_TYPE_ID }>(db, t, &mut res);
        }
    }

    res
}

// Rows of `movie_info` that join with the rows bound so far.
pub fn join_mi<const CI_ROLE_ID: i32, const MI_INFO_TYPE_ID: i32>(
    db: &Db,
    t: &Title,
    res: &mut Vec<RowTMiMcCi>,
) {
    for i in 0..db.movie_infos.len() {
        let mi = &db.movie_infos[i];
        if t.id == mi.movie_id && mi.info_type_id == MI_INFO_TYPE_ID {
            join_mc::<{ CI_ROLE_ID }>(db, t, mi, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc<const CI_ROLE_ID: i32>(
    db: &Db,
    t: &Title,
    mi: &MovieInfo,
    res: &mut Vec<RowTMiMcCi>,
) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id {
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
    res: &mut Vec<RowTMiMcCi>,
) {
    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if t.id == ci.movie_id && ci.role_id == CI_ROLE_ID {
            res.push(RowTMiMcCi {
                t_id: t.id,
                mi_id: mi.id,
                mc_id: mc.id,
                ci_id: ci.id,
            });
        }
    }
}

// Query 48: CI_ROLE_ID=2, MI_INFO_TYPE_ID=16, T_PRODUCTION_YEAR_GT=2005, T_PRODUCTION_YEAR_LT=2009.
pub fn q48(db: &Db) -> Vec<RowTMiMcCi> {
    query::<2, 16, 2005, 2009>(db)
}
