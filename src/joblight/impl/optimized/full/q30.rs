use super::super::q30::{TitleIndex, YEAR_GT};
use crate::schema::{Db, RowTCiMc};

pub fn q30(db: &Db) -> Vec<RowTCiMc> {
    let mut titles = Vec::new();
    for i in 0..db.titles.len() {
        let title = &db.titles[i];
        if title.production_year > YEAR_GT {
            titles.push((title.id, title.id));
        }
    }
    if titles.len() == 0 || db.movie_companies.len() == 0 {
        return Vec::new();
    }

    let mut companies = Vec::new();
    for i in 0..db.movie_companies.len() {
        let company = &db.movie_companies[i];
        companies.push((company.movie_id, company.id));
    }
    let index = TitleIndex::new(&titles, &companies);
    let mut output = Vec::new();
    for i in 0..db.cast_infos.len() {
        let cast = &db.cast_infos[i];
        index.emit(cast.movie_id, cast.id, &mut output);
    }
    output
}
