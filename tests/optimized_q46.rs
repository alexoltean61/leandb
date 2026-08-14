use joblight::optimized::compact::q46 as compact;
use joblight::schema::*;
use joblight::{hash_join, nested_loop, optimized};

fn database(key: i32) -> Db {
    Db {
        titles: [2008, 2009, 2013, 2014]
            .into_iter()
            .map(|production_year| Title {
                id: key,
                title: String::new(),
                imdb_index: String::new(),
                kind_id: 1,
                production_year,
                imdb_id: 0,
                phonetic_code: String::new(),
                episode_of_id: 0,
                season_nr: 0,
                episode_nr: 0,
                series_years: String::new(),
                md5sum: String::new(),
            })
            .collect(),
        movie_infos: [3, 3, 105]
            .into_iter()
            .enumerate()
            .map(|(i, info_type_id)| MovieInfo {
                id: (i % 2) as i32,
                movie_id: key,
                info_type_id,
                info: String::new(),
                note: String::new(),
            })
            .collect(),
        movie_info_idxs: [101, 101, 100]
            .into_iter()
            .enumerate()
            .map(|(i, info_type_id)| MovieInfoIdx {
                id: (i % 2) as i32,
                movie_id: key,
                info_type_id,
                info: String::new(),
                note: String::new(),
            })
            .collect(),
        cast_infos: (0..5)
            .map(|i| CastInfo {
                id: i % 3,
                person_id: 0,
                movie_id: key,
                person_role_id: 0,
                note: String::new(),
                nr_order: 0,
                role_id: 1,
            })
            .collect(),
        movie_companies: Vec::new(),
        movie_keywords: Vec::new(),
    }
}

fn bag(rows: Vec<RowTMiMiIdxCi>) -> Vec<(i32, i32, i32, i32)> {
    let mut rows: Vec<_> = rows
        .into_iter()
        .map(|r| (r.t_id, r.mi_id, r.mi_idx_id, r.ci_id))
        .collect();
    rows.sort_unstable();
    rows
}

fn compare(db: &Db) {
    let projected = compact::CompactDb {
        titles: db
            .titles
            .iter()
            .map(|row| compact::Title {
                id: row.id,
                production_year: row.production_year,
            })
            .collect(),
        movie_infos: db
            .movie_infos
            .iter()
            .map(|row| compact::MovieInfo {
                id: row.id,
                movie_id: row.movie_id,
                info_type_id: row.info_type_id,
            })
            .collect(),
        movie_info_idxs: db
            .movie_info_idxs
            .iter()
            .map(|row| compact::MovieInfo {
                id: row.id,
                movie_id: row.movie_id,
                info_type_id: row.info_type_id,
            })
            .collect(),
        cast_infos: db
            .cast_infos
            .iter()
            .map(|row| compact::CastInfo {
                id: row.id,
                movie_id: row.movie_id,
            })
            .collect(),
    };
    let expected = bag(nested_loop::q46::q46(db));
    assert_eq!(bag(compact::q46_compact(&projected)), expected);
    assert_eq!(bag(optimized::full::q46::q46(db)), bag(nested_loop::q46::q46(db)));
    assert_eq!(bag(optimized::full::q46::q46(db)), bag(hash_join::q46::q46(db)));
    assert_eq!(
        bag(optimized::q46::query::<105, 100, 2000, 2020>(db)),
        bag(nested_loop::q46::query::<105, 100, 2000, 2020>(db))
    );
}

#[test]
fn duplicates_signed_extremes_and_strict_year_boundaries() {
    for key in [i32::MIN, -1, 0, 7, i32::MAX] {
        let db = database(key);
        assert_eq!(optimized::full::q46::q46(&db).len(), 40);
        compare(&db);
    }
}

fn next(state: &mut u64) -> usize {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    (*state >> 32) as usize
}

#[test]
fn generated_unsorted_empty_and_disjoint_inputs() {
    let mut state = 42;
    let keys = [i32::MIN, -1, 0, 7, i32::MAX];
    for _ in 0..300 {
        let mut db = database(0);
        for row in &mut db.titles {
            row.id = keys[next(&mut state) % 5];
        }
        for row in &mut db.movie_infos {
            row.movie_id = keys[next(&mut state) % 5];
        }
        for row in &mut db.movie_info_idxs {
            row.movie_id = keys[next(&mut state) % 5];
        }
        for row in &mut db.cast_infos {
            row.movie_id = keys[next(&mut state) % 5];
        }
        db.titles.truncate(next(&mut state) % 5);
        db.movie_infos.truncate(next(&mut state) % 4);
        db.movie_info_idxs.truncate(next(&mut state) % 4);
        db.cast_infos.truncate(next(&mut state) % 6);
        compare(&db);
    }
}

#[test]
fn cast_prefilter_drops_unmatched_cast_and_candidates_without_cast() {
    let mut db = database(7);
    // Movie 8 survives all small-input filters, but has no cast rows.
    let mut other = database(8);
    let title = other.titles.remove(1);
    db.titles.push(title);
    let info = other.movie_infos.remove(0);
    db.movie_infos.push(info);
    let idx = other.movie_info_idxs.remove(0);
    db.movie_info_idxs.push(idx);
    // These signed/wide cast keys cannot survive the small-input intersection.
    for key in [i32::MIN, -1, 0, 9, i32::MAX] {
        let cast = database(key).cast_infos.remove(0);
        db.cast_infos.push(cast);
    }
    let plan = optimized::q46::prepare::<3, 101, 2008, 2014>(&db);
    assert!(plan.distinct_keys.is_empty());
    assert_eq!(plan.surviving_keys, vec![2, 2, 2, 1]);
    assert_eq!(plan.groups, 1);
    assert_eq!(plan.columns[3].values.len(), 5);
    assert_eq!(optimized::full::q46::q46(&db).len(), 40);
    compare(&db);
}

#[test]
fn index_seed_reduces_before_grouping_cast() {
    let mut db = database(7);
    let mut other = database(8);
    db.titles.truncate(2); // One qualifying title for movie 7.
    db.titles.push(other.titles.remove(1)); // Qualifying title for movie 8.
    db.movie_infos.push(database(7).movie_infos.remove(0));
    db.movie_info_idxs.push(other.movie_info_idxs.remove(0));

    // Title has two rows and two distinct keys. Movie info has three rows
    // for one key. Movie 8 has cast and index rows but must fail reduction.
    db.cast_infos.push(other.cast_infos.remove(0));
    let plan = optimized::q46::prepare::<3, 101, 2008, 2014>(&db);
    assert_eq!(plan.seed_relation, 2);
    assert_eq!(plan.reduction_order, vec![2, 0, 1, 3]);
    assert_eq!(plan.surviving_keys, vec![2, 2, 1, 1]);
    compare(&db);
}
