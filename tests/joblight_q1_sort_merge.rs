use joblight::nested_loop::q1::{q1, query};
use joblight::schema::{Db, MovieCompanies, MovieInfoIdx, RowMcTMiIdx, Title};
use joblight::sort_merge::q1::{q1 as q1_sort_merge, query as query_sort_merge};

fn database(titles: &[i32], companies: &[(i32, i32)], infos: &[(i32, i32)]) -> Db {
    Db {
        titles: titles
            .iter()
            .map(|&id| Title {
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
            })
            .collect(),
        movie_companies: companies
            .iter()
            .enumerate()
            .map(|(i, &(movie_id, company_type_id))| MovieCompanies {
                id: i as i32,
                movie_id,
                company_id: 0,
                company_type_id,
                note: String::new(),
            })
            .collect(),
        movie_info_idxs: infos
            .iter()
            .enumerate()
            .map(|(i, &(movie_id, info_type_id))| MovieInfoIdx {
                id: i as i32,
                movie_id,
                info_type_id,
                info: String::new(),
                note: String::new(),
            })
            .collect(),
        cast_infos: Vec::new(),
        movie_infos: Vec::new(),
        movie_keywords: Vec::new(),
    }
}

fn bag(rows: Vec<RowMcTMiIdx>) -> Vec<(i32, i32, i32)> {
    let mut rows: Vec<_> = rows
        .into_iter()
        .map(|r| (r.mc_id, r.t_id, r.mi_idx_id))
        .collect();
    rows.sort_unstable();
    rows
}

#[test]
fn unsorted_inputs_preserve_duplicate_multiplicities_and_filters() {
    let mut db = database(
        &[9, 2, 1, 2],
        &[(2, 2), (9, 1), (1, 2), (2, 2), (99, 2)],
        &[(2, 112), (1, 112), (2, 7), (2, 112), (-1, 112)],
    );
    // Include identical rows as well as distinct rows sharing a join key.
    db.movie_companies[3].id = db.movie_companies[0].id;
    db.movie_info_idxs[3].id = db.movie_info_idxs[0].id;
    let result = q1_sort_merge(&db);
    assert_eq!(result.len(), 9); // 2 companies * 2 titles * 2 infos, plus movie 1.
    assert!(result.windows(2).all(|pair| pair[0].t_id <= pair[1].t_id));
    assert_eq!(bag(result), bag(q1(&db)));
    assert_eq!(
        db.titles.iter().map(|t| t.id).collect::<Vec<_>>(),
        [9, 2, 1, 2]
    );
    assert_eq!(
        db.movie_companies
            .iter()
            .map(|r| r.movie_id)
            .collect::<Vec<_>>(),
        [2, 9, 1, 2, 99]
    );
    assert_eq!(
        db.movie_info_idxs
            .iter()
            .map(|r| r.movie_id)
            .collect::<Vec<_>>(),
        [2, 1, 2, 2, -1]
    );
}

#[test]
fn empty_filtered_and_disjoint_inputs() {
    for db in [
        database(&[], &[(1, 2)], &[(1, 112)]),
        database(&[1], &[], &[(1, 112)]),
        database(&[1], &[(1, 2)], &[]),
        database(&[1], &[(1, 1)], &[(1, 112)]),
        database(&[1], &[(1, 2)], &[(1, 7)]),
        database(&[1, 4], &[(2, 2), (5, 2)], &[(3, 112), (6, 112)]),
    ] {
        assert!(q1_sort_merge(&db).is_empty());
        assert_eq!(bag(q1_sort_merge(&db)), bag(q1(&db)));
    }
}

#[test]
fn signed_key_extremes() {
    let db = database(
        &[i32::MAX, 0, i32::MIN, -1],
        &[(i32::MIN, 2), (i32::MAX, 2), (-1, 2), (0, 2)],
        &[(i32::MAX, 112), (-1, 112), (0, 112), (i32::MIN, 112)],
    );
    assert_eq!(q1_sort_merge(&db).len(), 4);
    assert_eq!(bag(q1_sort_merge(&db)), bag(q1(&db)));
}

#[test]
fn generated_bags_match_nested_loop_for_multiple_parameters() {
    let mut state = 42_u64;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 32) as u32
    };
    for _ in 0..400 {
        let nt = (next() % 18) as usize;
        let nc = (next() % 18) as usize;
        let ni = (next() % 18) as usize;
        let titles: Vec<_> = (0..nt).map(|_| (next() % 7) as i32 - 3).collect();
        let companies: Vec<_> = (0..nc)
            .map(|_| ((next() % 7) as i32 - 3, if next() % 2 == 0 { 2 } else { 1 }))
            .collect();
        let infos: Vec<_> = (0..ni)
            .map(|_| {
                (
                    (next() % 7) as i32 - 3,
                    if next() % 2 == 0 { 112 } else { 7 },
                )
            })
            .collect();
        let db = database(&titles, &companies, &infos);
        assert_eq!(bag(q1_sort_merge(&db)), bag(q1(&db)));
        assert_eq!(bag(query_sort_merge::<7, 1>(&db)), bag(query::<7, 1>(&db)));
    }
}
