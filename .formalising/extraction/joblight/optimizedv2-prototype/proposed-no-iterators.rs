//! Experimental Q46: intersect the three filtered inputs before reading cast.
//! The separately proved `q46` implementation remains the baseline.
use crate::optimized::index::{KeyIndex, filled};
use crate::optimized::join::{JoinPlan, choose_seed, group_column, reduce, reduction_order};
use crate::optimized::q46::{execute, scan_0, scan_1, scan_2};
use crate::schema::{Db, RowTMiMiIdxCi};

/// Copy only cast rows whose movie key survived all three filtered inputs.
/// Presence is tracked by seed ordinal; duplicate payloads are copied separately.
fn scan_cast(db: &Db, index: &KeyIndex, candidates: &Vec<usize>, seed_rows: &Vec<(i32, i32)>) -> (Vec<(i32, i32)>, Vec<usize>) {
    let mut rows = Vec::new();
    let mut present = filled(index.len(), 0);
    if index.is_dense() {
        let mut largest = 0;
        if seed_rows.len() > 0 {
            largest = seed_rows[0].0;
            for i in 1..seed_rows.len() {
                let key = seed_rows[i].0;
                if key > largest {
                    largest = key;
                }
            }
        }
        let largest = largest as usize;
        let mut membership = filled(largest + 1, 0);
        for i in 0..seed_rows.len() {
            let row = &seed_rows[i];
            if let Some(ordinal) = index.lookup(row.0) {
                if candidates[ordinal] != 0 {
                    let code = ordinal + 1;
                    membership[row.0 as usize] = code;
                }
            }
        }
        for i in 0..db.cast_infos.len() {
            let row = &db.cast_infos[i];
            if row.movie_id >= 0 && (row.movie_id as usize) < membership.len() {
                let code = membership[row.movie_id as usize];
                if code != 0 {
                    rows.push((row.movie_id, row.id));
                    present[code - 1] = 1;
                }
            }
        }
    } else {
        for i in 0..db.cast_infos.len() {
            let row = &db.cast_infos[i];
            if let Some(ordinal) = index.lookup(row.movie_id) {
                if candidates[ordinal] != 0 {
                    rows.push((row.movie_id, row.id));
                    present[ordinal] = 1;
                }
            }
        }
    }
    (rows, present)
}

/// Drop candidates without cast rows and assign compact final group codes.
fn finish_groups(candidates: &mut Vec<usize>, present: &Vec<usize>) -> usize {
    let mut groups = 0;
    for ordinal in 0..candidates.len() {
        if candidates[ordinal] != 0 && present[ordinal] != 0 {
            groups += 1;
            candidates[ordinal] = groups;
        } else {
            candidates[ordinal] = 0;
        }
    }
    groups
}

pub fn prepare<
    const MI_INFO_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> JoinPlan {
    let mut inputs = Vec::new();
    inputs.push(scan_0::<T_PRODUCTION_YEAR_GT, T_PRODUCTION_YEAR_LT>(db));
    inputs.push(scan_1::<MI_INFO_TYPE_ID>(db));
    inputs.push(scan_2::<MI_IDX_INFO_TYPE_ID>(db));
    let (index, distinct, seed) = choose_seed(&inputs);
    let mut order = reduction_order(&inputs, &distinct);
    let (mut group_ids, candidates, mut survivors) = reduce(&inputs, &index, &order);
    // An empty intersection needs no cast scan or cast index.
    let mut groups = 0;
    if candidates > 0 {
        let (cast, present) = scan_cast(db, &index, &group_ids, &inputs[seed]);
        groups = finish_groups(&mut group_ids, &present);
        inputs.push(cast);
    }
    order.push(3);
    survivors.push(groups);
    let mut columns = Vec::new();
    if groups > 0 {
        for relation in 0..inputs.len() {
            columns.push(group_column(&inputs[relation], &index, &group_ids, groups));
        }
    }
    JoinPlan {
        columns,
        groups,
        seed_relation: seed,
        dense_lookup: index.is_dense(),
        // Only the three small inputs are measured; no cast distinct index exists.
        distinct_keys: distinct,
        reduction_order: order,
        surviving_keys: survivors,
    }
}

pub fn query<
    const MI_INFO_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &Db,
) -> Vec<RowTMiMiIdxCi> {
    let plan = prepare::<
        MI_INFO_TYPE_ID,
        MI_IDX_INFO_TYPE_ID,
        T_PRODUCTION_YEAR_GT,
        T_PRODUCTION_YEAR_LT,
    >(db);
    execute(&plan)
}

pub fn q46(db: &Db) -> Vec<RowTMiMiIdxCi> {
    query::<3, 101, 2008, 2014>(db)
}
