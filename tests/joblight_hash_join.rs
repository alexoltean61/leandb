use joblight::schema::*;
use joblight::{hash_join, nested_loop};

macro_rules! compare {
    ($db:expr, $module:ident, $query:ident, $($field:ident),+) => {{
        let mut expected: Vec<_> = nested_loop::$module::$query($db).into_iter()
            .map(|row| vec![$(row.$field),+]).collect();
        let mut actual: Vec<_> = hash_join::$module::$query($db).into_iter()
            .map(|row| vec![$(row.$field),+]).collect();
        expected.sort_unstable();
        actual.sort_unstable();
        assert_eq!(actual, expected, "{}", stringify!($query));
    }};
}

fn compare_all(db: &Db) {
    compare!(db, q1, q1, mc_id, t_id, mi_idx_id);
    compare!(db, q2, q2, mc_id, t_id, mi_idx_id);
    compare!(db, q3_4, q3, mc_id, t_id, mi_idx_id);
    compare!(db, q3_4, q4, mc_id, t_id, mi_idx_id);
    compare!(db, q5, q5, mc_id, t_id, mk_id);
    compare!(db, q6_8, q6, t_id, mi_id, mk_id);
    compare!(db, q6_8, q7, t_id, mi_id, mk_id);
    compare!(db, q6_8, q8, t_id, mi_id, mk_id);
    compare!(db, q9_11, q9, t_id, mi_idx_id, mk_id);
    compare!(db, q9_11, q10, t_id, mi_idx_id, mk_id);
    compare!(db, q9_11, q11, t_id, mi_idx_id, mk_id);
    compare!(db, q12_14, q12, t_id, mi_id, mc_id);
    compare!(db, q12_14, q13, t_id, mi_id, mc_id);
    compare!(db, q12_14, q14, t_id, mi_id, mc_id);
    compare!(db, q15_and_17_18, q15, mk_id, t_id, ci_id);
    compare!(db, q16_and_19, q16, mk_id, t_id, ci_id);
    compare!(db, q15_and_17_18, q17, mk_id, t_id, ci_id);
    compare!(db, q15_and_17_18, q18, mk_id, t_id, ci_id);
    compare!(db, q16_and_19, q19, mk_id, t_id, ci_id);
    compare!(db, q20_22, q20, ci_id, t_id);
    compare!(db, q20_22, q21, ci_id, t_id);
    compare!(db, q20_22, q22, ci_id, t_id);
    compare!(db, q23_25, q23, ci_id, t_id, mc_id);
    compare!(db, q23_25, q24, ci_id, t_id, mc_id);
    compare!(db, q23_25, q25, ci_id, t_id, mc_id);
    compare!(db, q26_27, q26, ci_id, t_id, mc_id);
    compare!(db, q26_27, q27, ci_id, t_id, mc_id);
    compare!(db, q28_29, q28, t_id, ci_id, mc_id);
    compare!(db, q28_29, q29, t_id, ci_id, mc_id);
    compare!(db, q30, q30, t_id, ci_id, mc_id);
    compare!(db, q31, q31, t_id, mk_id, mc_id);
    compare!(db, q32, q32, t_id, mk_id, mc_id);
    compare!(db, q33, q33, t_id, mk_id, mc_id);
    compare!(db, q34_and_36, q34, t_id, mi_id, mi_idx_id, mc_id);
    compare!(db, q35, q35, t_id, mi_id, mi_idx_id, mc_id);
    compare!(db, q34_and_36, q36, t_id, mi_id, mi_idx_id, mc_id);
    compare!(db, q37, q37, t_id, mi_id, mc_id, mi_idx_id);
    compare!(db, q38, q38, t_id, mi_id, mi_idx_id, mk_id);
    compare!(db, q39, q39, t_id, mi_id, mi_idx_id, mk_id);
    compare!(db, q40, q40, t_id, mi_id, mi_idx_id, mk_id);
    compare!(db, q41_and_43, q41, t_id, mi_id, mc_id, mk_id);
    compare!(db, q42, q42, t_id, mi_id, mc_id, mk_id);
    compare!(db, q41_and_43, q43, t_id, mi_id, mc_id, mk_id);
    compare!(db, q44, q44, ci_id, t_id, mk_id, mc_id);
    compare!(db, q45_and_47, q45, t_id, mi_id, mi_idx_id, ci_id);
    compare!(db, q46, q46, t_id, mi_id, mi_idx_id, ci_id);
    compare!(db, q45_and_47, q47, t_id, mi_id, mi_idx_id, ci_id);
    compare!(db, q48, q48, t_id, mi_id, mc_id, ci_id);
    compare!(db, q49, q49, t_id, mi_id, mc_id, ci_id);
    compare!(db, q50, q50, t_id, mi_id, mc_id, ci_id);
    compare!(db, q51_52, q51, t_id, ci_id, mk_id);
    compare!(db, q51_52, q52, t_id, ci_id, mk_id);
    compare!(db, q53_55, q53, t_id, mk_id, mc_id, mi_id);
    compare!(db, q53_55, q54, t_id, mk_id, mc_id, mi_id);
    compare!(db, q53_55, q55, t_id, mk_id, mc_id, mi_id);
    compare!(
        db,
        q56_57_and_66_67,
        q56,
        t_id,
        mi_id,
        mi_idx_id,
        mk_id,
        mc_id
    );
    compare!(
        db,
        q56_57_and_66_67,
        q57,
        t_id,
        mi_id,
        mi_idx_id,
        mk_id,
        mc_id
    );
    compare!(db, q58_and_60, q58, t_id, mi_id, mc_id, ci_id, mk_id);
    compare!(db, q59, q59, t_id, mi_id, mc_id, ci_id, mk_id);
    compare!(db, q58_and_60, q60, t_id, mi_id, mc_id, ci_id, mk_id);
    compare!(db, q61, q61, t_id, mi_id, mi_idx_id, ci_id, mk_id);
    compare!(db, q62_and_70, q62, t_id, mi_id, mi_idx_id, ci_id, mk_id);
    compare!(db, q63_64, q63, t_id, ci_id, mk_id, mi_idx_id);
    compare!(db, q63_64, q64, t_id, ci_id, mk_id, mi_idx_id);
    compare!(db, q65, q65, t_id, mk_id, mc_id, mi_id);
    compare!(
        db,
        q56_57_and_66_67,
        q66,
        t_id,
        mi_id,
        mi_idx_id,
        mk_id,
        mc_id
    );
    compare!(
        db,
        q56_57_and_66_67,
        q67,
        t_id,
        mi_id,
        mi_idx_id,
        mk_id,
        mc_id
    );
    compare!(db, q68_69, q68, t_id, mi_id, mc_id, ci_id, mk_id);
    compare!(db, q68_69, q69, t_id, mi_id, mc_id, ci_id, mk_id);
    compare!(db, q62_and_70, q70, t_id, mi_id, mi_idx_id, ci_id, mk_id);
}

fn populated(key: i32) -> Db {
    Db {
        titles: [1880, 1950, 1985, 1995, 1998, 2001, 2007, 2012, 2015]
            .into_iter()
            .map(|year| Title {
                id: key,
                title: String::new(),
                imdb_index: String::new(),
                kind_id: 1,
                production_year: year,
                imdb_id: 0,
                phonetic_code: String::new(),
                episode_of_id: 0,
                season_nr: 0,
                episode_nr: 0,
                series_years: String::new(),
                md5sum: String::new(),
            })
            .collect(),
        cast_infos: [1, 2, 4, 7, 1]
            .into_iter()
            .enumerate()
            .map(|(i, role_id)| CastInfo {
                id: (i % 3) as i32,
                person_id: 0,
                movie_id: key,
                person_role_id: 0,
                note: String::new(),
                nr_order: 0,
                role_id,
            })
            .collect(),
        movie_companies: [(0, 1), (0, 2), (22956, 1), (22956, 2), (22956, 2)]
            .into_iter()
            .enumerate()
            .map(|(i, (company_id, company_type_id))| MovieCompanies {
                id: (i % 3) as i32,
                movie_id: key,
                company_id,
                company_type_id,
                note: String::new(),
            })
            .collect(),
        movie_infos: [3, 8, 16, 105, 3]
            .into_iter()
            .enumerate()
            .map(|(i, info_type_id)| MovieInfo {
                id: (i % 3) as i32,
                movie_id: key,
                info_type_id,
                info: String::new(),
                note: String::new(),
            })
            .collect(),
        movie_info_idxs: [100, 101, 112, 113, 100]
            .into_iter()
            .enumerate()
            .map(|(i, info_type_id)| MovieInfoIdx {
                id: (i % 3) as i32,
                movie_id: key,
                info_type_id,
                info: String::new(),
                note: String::new(),
            })
            .collect(),
        movie_keywords: [117, 398, 7084, 8200, 117]
            .into_iter()
            .enumerate()
            .map(|(i, keyword_id)| MovieKeyword {
                id: (i % 3) as i32,
                movie_id: key,
                keyword_id,
            })
            .collect(),
    }
}

#[test]
fn all_query_bags_match_with_duplicate_title_keys_and_payload_ids() {
    for key in [i32::MIN, -1, 0, 7, i32::MAX] {
        compare_all(&populated(key));
    }
}

fn next(state: &mut u64) -> u32 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    (*state >> 32) as u32
}

#[test]
fn all_query_bags_match_on_generated_unsorted_and_empty_inputs() {
    let keys = [i32::MIN, -1, 0, 1, i32::MAX];
    let mut state = 42;
    for _ in 0..100 {
        let mut db = populated(0);
        for row in &mut db.titles {
            row.id = keys[next(&mut state) as usize % keys.len()];
        }
        for row in &mut db.movie_companies {
            row.movie_id = keys[next(&mut state) as usize % keys.len()];
        }
        for row in &mut db.movie_infos {
            row.movie_id = keys[next(&mut state) as usize % keys.len()];
        }
        for row in &mut db.movie_info_idxs {
            row.movie_id = keys[next(&mut state) as usize % keys.len()];
        }
        for row in &mut db.movie_keywords {
            row.movie_id = keys[next(&mut state) as usize % keys.len()];
        }
        for row in &mut db.cast_infos {
            row.movie_id = keys[next(&mut state) as usize % keys.len()];
        }
        db.titles.truncate(next(&mut state) as usize % 10);
        db.movie_companies.truncate(next(&mut state) as usize % 6);
        db.movie_infos.truncate(next(&mut state) as usize % 6);
        db.movie_info_idxs.truncate(next(&mut state) as usize % 6);
        db.movie_keywords.truncate(next(&mut state) as usize % 6);
        db.cast_infos.truncate(next(&mut state) as usize % 6);
        compare_all(&db);
    }
}
