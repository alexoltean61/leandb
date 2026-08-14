use joblight::optimized::compact::q61::{CompactDb, MovieInfo, q61_compact};

#[test]
fn q61_preserves_row_ids_and_duplicates_for_dense_and_sparse_keys() {
    for movie_id in [0, -1, i32::MAX] {
        let info = |id, info_type_id| MovieInfo {
            movie_id,
            id,
            info_type_id,
        };
        let mut db = CompactDb {
            title_ids: vec![movie_id, movie_id],
            movie_infos: vec![info(1, 3), info(2, 4), info(3, 3)],
            movie_info_idxs: vec![info(4, 101), info(5, 100)],
            cast_infos: vec![(42, 6), (movie_id, 7)],
            movie_keywords: vec![(movie_id, 8), (movie_id, 8), (movie_id, 9)],
        };
        let mut actual: Vec<_> = q61_compact(&db)
            .into_iter()
            .map(|r| (r.t_id, r.mi_id, r.mi_idx_id, r.ci_id, r.mk_id))
            .collect();
        actual.sort_unstable();
        let mut expected = Vec::new();
        for mi_id in [1, 3] {
            for mk_id in [8, 8, 8, 8, 9, 9] {
                expected.push((movie_id, mi_id, 5, 7, mk_id));
            }
        }
        assert_eq!(actual, expected);

        db.movie_keywords.clear();
        assert!(q61_compact(&db).is_empty());
    }
}
