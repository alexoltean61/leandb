use super::compact::q46::CompactDb;
use crate::schema::Db;
use crate::schema::RowTMiMiIdxCi;
use crate::optimized::index::{KeyIndex, filled};
use crate::optimized::join::{GroupColumn, JoinPlan, group_column, prefix_offsets};

struct MatchedRows {
    rows: Vec<(usize, i32)>,
    counts: Vec<usize>,
    keys: usize,
}

impl MatchedRows {
    fn new(ordinals: usize) -> Self {
        Self {
            rows: Vec::new(),
            counts: filled(ordinals, 0),
            keys: 0,
        }
    }

    #[inline]
    fn push(&mut self, ordinal: usize, payload: i32) {
        let previous = self.counts[ordinal];
        if previous == 0 {
            self.keys += 1;
        }
        let count = previous + 1;
        self.counts[ordinal] = count;
        self.rows.push((ordinal, payload));
    }
}

fn scan_title<const YEAR_GT: i32, const YEAR_LT: i32>(
    db: &impl Q46Input,
    index: &KeyIndex,
) -> MatchedRows {
    let mut matches = MatchedRows::new(index.len());
    for i in 0..db.title_len() {
        let (id, production_year) = db.title_row(i);
        if production_year > YEAR_GT && production_year < YEAR_LT {
            if let Some(ordinal) = index.lookup(id) {
                matches.push(ordinal, id);
            }
        }
    }
    matches
}

fn scan_movie_info<const INFO_TYPE: i32>(
    db: &impl Q46Input,
    index: &KeyIndex,
    title_counts: &Vec<usize>,
) -> MatchedRows {
    let mut matches = MatchedRows::new(index.len());
    for i in 0..db.movie_info_len() {
        let (movie_id, id, info_type_id) = db.movie_info_row(i);
        if info_type_id == INFO_TYPE {
            if let Some(ordinal) = index.lookup(movie_id) {
                if title_counts[ordinal] != 0 {
                    matches.push(ordinal, id);
                }
            }
        }
    }
    matches
}

/// Group only the payloads whose ordinals survived the full intersection.
fn group_matched(matches: &MatchedRows, group_ids: &Vec<usize>) -> GroupColumn {
    let mut counts = Vec::new();
    for ordinal in 0..group_ids.len() {
        if group_ids[ordinal] != 0 {
            counts.push(matches.counts[ordinal]);
        }
    }
    let offsets = prefix_offsets(&counts);
    let mut positions = Vec::new();
    for group in 0..counts.len() {
        positions.push(offsets[group]);
    }
    let mut values = Vec::new();
    for _ in 0..offsets[counts.len()] {
        values.push(0);
    }
    for i in 0..matches.rows.len() {
        let (ordinal, payload) = matches.rows[i];
        let code = group_ids[ordinal];
        if code != 0 {
            let group = code - 1;
            let position = positions[group];
            values[position] = payload;
            let next_position = position + 1;
            positions[group] = next_position;
        }
    }
    GroupColumn { offsets, values }
}

/// Seed from movie_info_idx, then probe in title, movie_info, cast_info order.
pub fn prepare<
    const MI_INFO_TYPE_ID: i32,
    const MI_IDX_INFO_TYPE_ID: i32,
    const T_PRODUCTION_YEAR_GT: i32,
    const T_PRODUCTION_YEAR_LT: i32,
>(
    db: &impl Q46Input,
) -> JoinPlan {
    let seed_rows = scan_2::<MI_IDX_INFO_TYPE_ID>(db);
    let index = KeyIndex::new(&seed_rows);
    let mut order = Vec::new();
    order.push(2);
    order.push(0);
    order.push(1);
    order.push(3);
    let mut survivors = Vec::new();
    survivors.push(index.len());
    let mut groups = 0;
    let mut columns = Vec::new();

    if index.len() > 0 {
        let titles = scan_title::<T_PRODUCTION_YEAR_GT, T_PRODUCTION_YEAR_LT>(db, &index);
        survivors.push(titles.keys);
        if titles.keys > 0 {
            let info = scan_movie_info::<MI_INFO_TYPE_ID>(db, &index, &titles.counts);
            survivors.push(info.keys);
            if info.keys > 0 {
                let (rows, counts) = scan_cast(db, &index, &info.counts, &seed_rows);
                let mut group_ids = filled(index.len(), 0);
                let cast = group_cast(&rows, &counts, &mut group_ids);
                groups = cast.offsets.len() - 1;
                if groups > 0 {
                    columns.push(group_matched(&titles, &group_ids));
                    columns.push(group_matched(&info, &group_ids));
                    columns.push(group_column(&seed_rows, &index, &group_ids, groups));
                    columns.push(cast);
                }
            }
        }
    }
    survivors.push(groups);

    JoinPlan {
        columns,
        groups,
        seed_relation: 2,
        dense_lookup: index.is_dense(),
        distinct_keys: Vec::new(),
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
    db: &impl Q46Input,
) -> Vec<RowTMiMiIdxCi> {
    let plan = prepare::<
        MI_INFO_TYPE_ID,
        MI_IDX_INFO_TYPE_ID,
        T_PRODUCTION_YEAR_GT,
        T_PRODUCTION_YEAR_LT,
    >(db);
    execute(&plan)
}

/// Full-row entry point, also available under `optimized::full::q46`.
pub use super::full::q46::q46;

/// Compact-row entry point, also available under `optimized::compact::q46`.
pub use super::compact::q46::q46_compact;

pub fn execute(plan: &JoinPlan) -> Vec<RowTMiMiIdxCi> {
    let mut result = Vec::new();
    for group in 0..plan.groups {
        emit_0(plan, group, &mut result);
    }
    result
}

fn scan_2<const MI_IDX_INFO_TYPE_ID: i32>(db: &impl Q46Input) -> Vec<(i32, i32)> {
    let mut mi_idx_rows = Vec::new();
    for i in 0..db.movie_info_idx_len() {
        let (movie_id, id, info_type_id) = db.movie_info_idx_row(i);
        if info_type_id == MI_IDX_INFO_TYPE_ID {
            mi_idx_rows.push((movie_id, id));
        }
    }
    mi_idx_rows
}

#[inline]
fn emit_0(plan: &JoinPlan, group: usize, res: &mut Vec<RowTMiMiIdxCi>) {
    for position in plan.columns[0].offsets[group]..plan.columns[0].offsets[group + 1] {
        let id_0 = plan.columns[0].values[position];
        emit_1(plan, group, id_0, res);
    }
}

#[inline]
fn emit_1(plan: &JoinPlan, group: usize, id_0: i32, res: &mut Vec<RowTMiMiIdxCi>) {
    for position in plan.columns[1].offsets[group]..plan.columns[1].offsets[group + 1] {
        let id_1 = plan.columns[1].values[position];
        emit_2(plan, group, id_0, id_1, res);
    }
}

#[inline]
fn emit_2(plan: &JoinPlan, group: usize, id_0: i32, id_1: i32, res: &mut Vec<RowTMiMiIdxCi>) {
    for position in plan.columns[2].offsets[group]..plan.columns[2].offsets[group + 1] {
        let id_2 = plan.columns[2].values[position];
        emit_3(plan, group, id_0, id_1, id_2, res);
    }
}

#[inline]
fn emit_3(
    plan: &JoinPlan,
    group: usize,
    id_0: i32,
    id_1: i32,
    id_2: i32,
    res: &mut Vec<RowTMiMiIdxCi>,
) {
    for position in plan.columns[3].offsets[group]..plan.columns[3].offsets[group + 1] {
        let id_3 = plan.columns[3].values[position];
        res.push(RowTMiMiIdxCi {
            t_id: id_0,
            mi_id: id_1,
            mi_idx_id: id_2,
            ci_id: id_3,
        });
    }
}

/// Retain every matching payload with its seed ordinal, in cast scan order.
fn scan_cast(
    db: &impl Q46Input,
    index: &KeyIndex,
    candidates: &Vec<usize>,
    seed_rows: &Vec<(i32, i32)>,
) -> (Vec<(usize, i32)>, Vec<usize>) {
    let mut rows = Vec::new();
    let mut counts = filled(index.len(), 0);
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
        for i in 0..db.cast_len() {
            let (movie_id, id) = db.cast_row(i);
            if movie_id >= 0 && (movie_id as usize) < membership.len() {
                let code = membership[movie_id as usize];
                if code != 0 {
                    let ordinal = code - 1;
                    rows.push((ordinal, id));
                    let count = counts[ordinal] + 1;
                    counts[ordinal] = count;
                }
            }
        }
    } else {
        for i in 0..db.cast_len() {
            let (movie_id, id) = db.cast_row(i);
            if let Some(ordinal) = index.lookup(movie_id) {
                if candidates[ordinal] != 0 {
                    rows.push((ordinal, id));
                    let count = counts[ordinal] + 1;
                    counts[ordinal] = count;
                }
            }
        }
    }
    (rows, counts)
}

/// Assign final group codes in seed order and scatter the retained cast payloads.
fn group_cast(
    rows: &Vec<(usize, i32)>,
    counts: &Vec<usize>,
    group_ids: &mut Vec<usize>,
) -> GroupColumn {
    let mut group_counts = Vec::new();
    for ordinal in 0..group_ids.len() {
        let count = counts[ordinal];
        if count > 0 {
            group_counts.push(count);
            group_ids[ordinal] = group_counts.len();
        } else {
            group_ids[ordinal] = 0;
        }
    }

    let offsets = prefix_offsets(&group_counts);
    let mut positions = Vec::new();
    for group in 0..group_counts.len() {
        positions.push(offsets[group]);
    }
    let mut values = Vec::new();
    for _ in 0..rows.len() {
        values.push(0);
    }
    for i in 0..rows.len() {
        let (ordinal, payload) = rows[i];
        let group = group_ids[ordinal] - 1;
        let position = positions[group];
        values[position] = payload;
        let next_position = position + 1;
        positions[group] = next_position;
    }
    GroupColumn { offsets, values }
}

/// Access the Q46 columns in either layout without copying the input tables.
pub trait Q46Input {
    fn title_len(&self) -> usize;
    /// Return the title ID and production year.
    fn title_row(&self, index: usize) -> (i32, i32);
    fn movie_info_len(&self) -> usize;
    /// Return the movie ID, row ID, and information type.
    fn movie_info_row(&self, index: usize) -> (i32, i32, i32);
    fn movie_info_idx_len(&self) -> usize;
    /// Return the movie ID, row ID, and information type.
    fn movie_info_idx_row(&self, index: usize) -> (i32, i32, i32);
    fn cast_len(&self) -> usize;
    /// Return the movie ID and row ID.
    fn cast_row(&self, index: usize) -> (i32, i32);
}

macro_rules! impl_q46_input {
    ($db:ty) => {
        impl Q46Input for $db {
            #[inline]
            fn title_len(&self) -> usize {
                self.titles.len()
            }

            #[inline]
            fn title_row(&self, index: usize) -> (i32, i32) {
                let row = &self.titles[index];
                (row.id, row.production_year)
            }

            #[inline]
            fn movie_info_len(&self) -> usize {
                self.movie_infos.len()
            }

            #[inline]
            fn movie_info_row(&self, index: usize) -> (i32, i32, i32) {
                let row = &self.movie_infos[index];
                (row.movie_id, row.id, row.info_type_id)
            }

            #[inline]
            fn movie_info_idx_len(&self) -> usize {
                self.movie_info_idxs.len()
            }

            #[inline]
            fn movie_info_idx_row(&self, index: usize) -> (i32, i32, i32) {
                let row = &self.movie_info_idxs[index];
                (row.movie_id, row.id, row.info_type_id)
            }

            #[inline]
            fn cast_len(&self) -> usize {
                self.cast_infos.len()
            }

            #[inline]
            fn cast_row(&self, index: usize) -> (i32, i32) {
                let row = &self.cast_infos[index];
                (row.movie_id, row.id)
            }
        }
    };
}

impl_q46_input!(Db);
impl_q46_input!(CompactDb);
