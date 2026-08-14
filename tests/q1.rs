#![allow(dead_code)]

#[path = "../src/main.rs"]
mod main;

use main::{
    CastInfo, Db, Q1, Title, q1, q1_indexed, q1_inline, q1_titles_first, q1_titles_first_iter,
};

fn cast_info(id: i32, person_id: i32, movie_id: i32) -> CastInfo {
    CastInfo {
        id,
        person_id,
        movie_id,
        person_role_id: 0,
        note: String::new(),
        nr_order: 0,
        role_id: 0,
    }
}

fn title(id: i32, imdb_id: i32) -> Title {
    Title {
        id,
        title: String::new(),
        imdb_index: String::new(),
        kind_id: 0,
        production_year: 0,
        imdb_id,
        phonetic_code: String::new(),
        episode_of_id: 0,
        season_nr: 0,
        episode_nr: 0,
        series_years: String::new(),
        md5sum: String::new(),
    }
}

fn test_db() -> Db {
    Db {
        // Cast rows deliberately alternate between titles. The final row has
        // no matching title and should be omitted by every variant.
        cast_infos: vec![
            cast_info(1, 10, 1),
            cast_info(2, 20, 2),
            cast_info(3, 30, 1),
            cast_info(4, 40, 999),
        ],
        // Reverse ID order so title-first traversal has observably different
        // output ordering from cast-info-first traversal.
        titles: vec![title(2, 202), title(1, 101)],
    }
}

fn rows(result: Vec<Q1>) -> Vec<(i32, i32, i32)> {
    result
        .into_iter()
        .map(|row| (row.t_imdb_id, row.ci_person_id, row.t_imdb_id_2))
        .collect()
}

#[test]
fn cast_info_first_variants_match_original_including_order() {
    let db = test_db();
    let expected = vec![(101, 10, 101), (202, 20, 202), (101, 30, 101)];

    assert_eq!(rows(q1(&db)), expected);
    assert_eq!(rows(q1_inline(&db)), expected);
    assert_eq!(rows(q1_indexed(&db)), expected);
}

#[test]
fn title_first_variants_match_each_other_and_return_the_same_rows() {
    let db = test_db();
    let title_order = vec![(202, 20, 202), (101, 10, 101), (101, 30, 101)];

    assert_eq!(rows(q1_titles_first(&db)), title_order);
    assert_eq!(rows(q1_titles_first_iter(&db)), title_order);

    let mut original = rows(q1(&db));
    let mut reversed = rows(q1_titles_first(&db));
    original.sort_unstable();
    reversed.sort_unstable();
    assert_eq!(reversed, original);
}
