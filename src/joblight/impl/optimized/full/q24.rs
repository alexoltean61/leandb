use super::super::q24::{CompanyIndex, ROLE_ID};
use crate::schema::{Db, RowCiTMc};

pub fn q24(db: &Db) -> Vec<RowCiTMc> {
    let mut title_ids = Vec::new();
    for i in 0..db.titles.len() {
        title_ids.push(db.titles[i].id);
    }
    let mut companies = Vec::new();
    for i in 0..db.movie_companies.len() {
        let company = &db.movie_companies[i];
        companies.push((company.movie_id, company.id));
    }

    let index = CompanyIndex::new(&title_ids, &companies);
    let mut output = Vec::new();
    for i in 0..db.cast_infos.len() {
        let cast = &db.cast_infos[i];
        if cast.role_id == ROLE_ID {
            index.emit(cast.movie_id, cast.id, &mut output);
        }
    }
    output
}
