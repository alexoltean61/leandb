use super::compact::q61::CompactDb;
use super::index::{KeyIndex, filled};
use super::join::{GroupColumn, group_column};
use crate::schema::RowTMiMiIdxCiMk;

type Rows = Vec<(i32, i32)>;

struct Candidates {
    index: KeyIndex,
    stages: Vec<usize>,
}

impl Candidates {
    #[inline]
    fn retain(&mut self, stage: usize, movie_id: i32, id: i32, rows: &mut Rows) {
        if let Some(ordinal) = self.index.lookup(movie_id) {
            // A key can contribute multiple rows at the current stage.
            if self.stages[ordinal] >= stage - 1 {
                self.stages[ordinal] = stage;
                rows.push((movie_id, id));
            }
        }
    }

    fn scan_pairs(&mut self, stage: usize, input: &Rows) -> Rows {
        let mut rows = Vec::new();
        for i in 0..input.len() {
            let (movie_id, id) = input[i];
            self.retain(stage, movie_id, id, &mut rows);
        }
        rows
    }
}

/// Seed from the filtered index table and intersect keys as each relation is
/// scanned. Probe the large cast table only after checking keyword membership.
pub(super) fn execute(db: &CompactDb) -> Vec<RowTMiMiIdxCiMk> {
    let mut info_idx = Vec::new();
    for i in 0..db.movie_info_idxs.len() {
        let row = &db.movie_info_idxs[i];
        if row.info_type_id == 100 {
            info_idx.push((row.movie_id, row.id));
        }
    }
    if info_idx.len() == 0 {
        return Vec::new();
    }
    let index = KeyIndex::new(&info_idx);
    let stages = filled(index.len(), 0);
    let mut candidates = Candidates { index, stages };

    let mut titles = Vec::new();
    for i in 0..db.title_ids.len() {
        let id = db.title_ids[i];
        candidates.retain(1, id, id, &mut titles);
    }
    if titles.len() == 0 {
        return Vec::new();
    }

    let mut info = Vec::new();
    for i in 0..db.movie_infos.len() {
        let row = &db.movie_infos[i];
        if row.info_type_id == 3 {
            candidates.retain(2, row.movie_id, row.id, &mut info);
        }
    }
    if info.len() == 0 {
        return Vec::new();
    }
    let keywords = candidates.scan_pairs(3, &db.movie_keywords);
    if keywords.len() == 0 {
        return Vec::new();
    }
    let cast = candidates.scan_pairs(4, &db.cast_infos);
    if cast.len() == 0 {
        return Vec::new();
    }

    // Code zero excludes keys absent from at least one relation.
    let mut group_ids = filled(candidates.index.len(), 0);
    let mut groups = 0;
    for ordinal in 0..group_ids.len() {
        if candidates.stages[ordinal] == 4 {
            groups += 1;
            group_ids[ordinal] = groups;
        }
    }
    let index = &candidates.index;
    let columns = Columns {
        titles: group_column(&titles, index, &group_ids, groups),
        info: group_column(&info, index, &group_ids, groups),
        info_idx: group_column(&info_idx, index, &group_ids, groups),
        cast: group_column(&cast, index, &group_ids, groups),
        keywords: group_column(&keywords, index, &group_ids, groups),
    };

    // Q61 can materialize hundreds of millions of rows. Allocate the result
    // once using the product of the five relation sizes for each group.
    let mut result_len = 0;
    for group in 0..groups {
        result_len += group_len(&columns.titles, group)
            * group_len(&columns.info, group)
            * group_len(&columns.info_idx, group)
            * group_len(&columns.cast, group)
            * group_len(&columns.keywords, group);
    }
    let mut output = Vec::with_capacity(result_len);
    for group in 0..groups {
        for t in columns.titles.offsets[group]..columns.titles.offsets[group + 1] {
            for mi in columns.info.offsets[group]..columns.info.offsets[group + 1] {
                emit(
                    &columns,
                    group,
                    columns.titles.values[t],
                    columns.info.values[mi],
                    &mut output,
                );
            }
        }
    }
    output
}

struct Columns {
    titles: GroupColumn,
    info: GroupColumn,
    info_idx: GroupColumn,
    cast: GroupColumn,
    keywords: GroupColumn,
}

#[inline]
fn group_len(column: &GroupColumn, group: usize) -> usize {
    column.offsets[group + 1] - column.offsets[group]
}

#[inline]
fn emit(columns: &Columns, group: usize, t_id: i32, mi_id: i32, output: &mut Vec<RowTMiMiIdxCiMk>) {
    for mi_idx in columns.info_idx.offsets[group]..columns.info_idx.offsets[group + 1] {
        let mi_idx_id = columns.info_idx.values[mi_idx];
        for ci in columns.cast.offsets[group]..columns.cast.offsets[group + 1] {
            let ci_id = columns.cast.values[ci];
            for mk in columns.keywords.offsets[group]..columns.keywords.offsets[group + 1] {
                output.push(RowTMiMiIdxCiMk {
                    t_id,
                    mi_id,
                    mi_idx_id,
                    ci_id,
                    mk_id: columns.keywords.values[mk],
                });
            }
        }
    }
}
