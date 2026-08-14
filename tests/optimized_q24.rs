use joblight::schema::{CastInfo, Db, MovieCompanies, RowCiTMc, Title};
use joblight::optimized::compact::q24::{CastRow, CompactDb, q24_compact};
use joblight::optimized::full::q24::q24;

fn title(id: i32) -> Title {
    Title {
        id,
        title: String::new(),
        imdb_index: String::new(),
        kind_id: 0,
        production_year: 0,
        imdb_id: 0,
        phonetic_code: String::new(),
        episode_of_id: 0,
        season_nr: 0,
        episode_nr: 0,
        series_years: String::new(),
        md5sum: String::new(),
    }
}

fn cast(id: i32, movie_id: i32, role_id: i32) -> CastInfo {
    CastInfo {
        id,
        person_id: 0,
        movie_id,
        person_role_id: 0,
        note: String::new(),
        nr_order: 0,
        role_id,
    }
}

fn company(movie_id: i32, id: i32) -> MovieCompanies {
    MovieCompanies {
        id,
        movie_id,
        company_id: 0,
        company_type_id: 0,
        note: String::new(),
    }
}

fn bag(rows: Vec<RowCiTMc>) -> Vec<(i32, i32, i32)> {
    let mut values: Vec<_> = rows
        .into_iter()
        .map(|row| (row.ci_id, row.t_id, row.mc_id))
        .collect();
    values.sort_unstable();
    values
}

#[test]
fn dense_and_sparse_keys_preserve_the_result_bag() {
    for key in [7, -7, i32::MAX] {
        let db = Db {
            titles: vec![title(key), title(key), title(15)],
            cast_infos: vec![
                cast(1, key, 4),
                cast(2, key, 4),
                cast(3, key, 2),
                cast(4, 12, 4),
                cast(5, 15, 4),
            ],
            movie_companies: vec![
                company(key, 20),
                company(key, 20),
                company(key, 21),
                company(12, 30),
            ],
            movie_infos: Vec::new(),
            movie_info_idxs: Vec::new(),
            movie_keywords: Vec::new(),
        };
        let projected = CompactDb {
            title_ids: db.titles.iter().map(|row| row.id).collect(),
            cast_infos: db
                .cast_infos
                .iter()
                .map(|row| CastRow {
                    id: row.id,
                    movie_id: row.movie_id,
                    role_id: row.role_id,
                })
                .collect(),
            movie_companies: db
                .movie_companies
                .iter()
                .map(|row| (row.movie_id, row.id))
                .collect(),
        };
        let expected = bag(joblight::nested_loop::q23_25::q24(&db));
        assert_eq!(expected.len(), 12);
        assert_eq!(bag(q24(&db)), expected);
        assert_eq!(bag(q24_compact(&projected)), expected);
    }
}
