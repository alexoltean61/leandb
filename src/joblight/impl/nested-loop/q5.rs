use crate::schema::{Db, MovieCompanies, RowMcTMk, Title};

/*
SELECT mc.id, t.id, mk.id FROM movie_companies mc,title t,movie_keyword mk
    WHERE t.id=mc.movie_id AND t.id=mk.movie_id AND mk.keyword_id=MK_KEYWORD_ID;
*/
pub fn query<const MK_KEYWORD_ID: i32>(db: &Db) -> Vec<RowMcTMk> {
    let mut res: Vec<RowMcTMk> = Vec::new();

    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        join_t::<{ MK_KEYWORD_ID }>(db, mc, &mut res);
    }

    res
}

// Rows of `title` that join with the rows bound so far.
pub fn join_t<const MK_KEYWORD_ID: i32>(db: &Db, mc: &MovieCompanies, res: &mut Vec<RowMcTMk>) {
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.id == mc.movie_id {
            join_mk::<{ MK_KEYWORD_ID }>(db, mc, t, res);
        }
    }
}

// Rows of `movie_keyword` that join with the rows bound so far.
pub fn join_mk<const MK_KEYWORD_ID: i32>(
    db: &Db,
    mc: &MovieCompanies,
    t: &Title,
    res: &mut Vec<RowMcTMk>,
) {
    for i in 0..db.movie_keywords.len() {
        let mk = &db.movie_keywords[i];
        if t.id == mk.movie_id && mk.keyword_id == MK_KEYWORD_ID {
            res.push(RowMcTMk {
                mc_id: mc.id,
                t_id: t.id,
                mk_id: mk.id,
            });
        }
    }
}

// Query 5: MK_KEYWORD_ID=117.
pub fn q5(db: &Db) -> Vec<RowMcTMk> {
    query::<117>(db)
}
