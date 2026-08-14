use crate::schema::{CastInfo, Db, MovieKeyword, RowCiTMkMc, Title};

/*
SELECT ci.id, t.id, mk.id, mc.id FROM cast_info ci,title t,movie_keyword mk,movie_companies mc
    WHERE t.id=ci.movie_id AND t.id=mk.movie_id AND t.id=mc.movie_id AND mk.keyword_id=MK_KEYWORD_ID;
*/
pub fn query<const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<RowCiTMkMc> {
    let mut res: Vec<RowCiTMkMc> = Vec::new();

    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        join_t::<{ MK_KEYWORD_ID }>(db, ci, &mut res);
    }

    res
}

// Rows of `title` that join with the rows bound so far.
pub fn join_t<const MK_KEYWORD_ID: i32>(db: &Db, ci: &CastInfo, res: &mut Vec<RowCiTMkMc>) {
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.id == ci.movie_id {
            join_mk::<{ MK_KEYWORD_ID }>(db, ci, t, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk<const MK_KEYWORD_ID: i32>(
    db: &Db,
    ci: &CastInfo,
    t: &Title,
    res: &mut Vec<RowCiTMkMc>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id && mk.keyword_id == MK_KEYWORD_ID {
            join_mc(db, ci, t, mk, res);
        }
    }
}

// Rows of `movie_companies` that join with the rows bound so far.
pub fn join_mc(db: &Db, ci: &CastInfo, t: &Title, mk: &MovieKeyword, res: &mut Vec<RowCiTMkMc>) {
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if t.id == mc.movie_id {
            res.push(RowCiTMkMc {
                ci_id: ci.id,
                t_id: t.id,
                mk_id: mk.id,
                mc_id: mc.id,
            });
        }
    }
}

// Query 44: MK_KEYWORD_ID=117.
pub fn q44(db: &Db) -> Vec<RowCiTMkMc> {
    query::<117>(db)
}
