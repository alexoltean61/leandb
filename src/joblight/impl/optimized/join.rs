use super::index::{KeyIndex, filled};

/// CSR-style payload storage: group g occupies values[offsets[g]..offsets[g+1]].
pub struct GroupColumn {
    pub offsets: Vec<usize>,
    pub values: Vec<i32>,
}

pub struct JoinPlan {
    pub columns: Vec<GroupColumn>,
    pub groups: usize,
    pub seed_relation: usize,
    pub dense_lookup: bool,
    pub distinct_keys: Vec<usize>,
    pub reduction_order: Vec<usize>,
    pub surviving_keys: Vec<usize>,
}

/// Measure distinct keys, retaining the most selective index. Cardinality ties
/// prefer fewer rows, then original relation order. Temporary other indexes drop.
pub(crate) fn choose_seed(inputs: &Vec<Vec<(i32, i32)>>) -> (KeyIndex, Vec<usize>, usize) {
    let mut best = KeyIndex::new(&inputs[0]);
    let mut distinct = Vec::new();
    distinct.push(best.len());
    let mut seed = 0;
    for relation in 1..inputs.len() {
        let candidate = KeyIndex::new(&inputs[relation]);
        distinct.push(candidate.len());
        if candidate.len() < best.len()
            || (candidate.len() == best.len() && inputs[relation].len() < inputs[seed].len())
        {
            best = candidate;
            seed = relation;
        }
    }
    (best, distinct, seed)
}

pub(crate) fn reduction_order(inputs: &Vec<Vec<(i32, i32)>>, cardinalities: &Vec<usize>) -> Vec<usize> {
    let mut order = Vec::new();
    for i in 0..inputs.len() {
        order.push(i);
    }
    for i in 1..order.len() {
        let selected = order[i];
        let mut j = i;
        while j > 0
            && (cardinalities[order[j - 1]] > cardinalities[selected]
                || (cardinalities[order[j - 1]] == cardinalities[selected]
                    && inputs[order[j - 1]].len() > inputs[selected].len()))
        {
            order[j] = order[j - 1];
            j -= 1;
        }
        order[j] = selected;
    }
    order
}

fn mark_present(rows: &Vec<(i32, i32)>, index: &KeyIndex, marks: &mut Vec<usize>, tag: usize) {
    for i in 0..rows.len() {
        if let Some(group) = index.lookup(rows[i].0) {
            marks[group] = tag;
        }
    }
}

fn intersect(live: &mut Vec<usize>, marks: &Vec<usize>, tag: usize) -> usize {
    let mut count = 0;
    for group in 0..live.len() {
        if marks[group] != tag {
            live[group] = 0;
        }
        count += live[group];
    }
    count
}

pub(crate) fn reduce(
    inputs: &Vec<Vec<(i32, i32)>>,
    index: &KeyIndex,
    order: &Vec<usize>,
) -> (Vec<usize>, usize, Vec<usize>) {
    let mut live = filled(index.len(), 1);
    let mut marks = filled(index.len(), 0);
    let mut counts = Vec::new();
    let mut remaining = index.len();
    counts.push(remaining);
    let mut rank = 1;
    while rank < order.len() && remaining > 0 {
        mark_present(&inputs[order[rank]], index, &mut marks, rank);
        remaining = intersect(&mut live, &marks, rank);
        counts.push(remaining);
        rank += 1;
    }
    // Compact surviving groups; dead keys map to zero, live groups to g+1.
    let mut groups = 0;
    for key in 0..live.len() {
        if live[key] != 0 {
            groups += 1;
            live[key] = groups;
        }
    }
    (live, groups, counts)
}

#[inline(always)]
pub(crate) fn group_code(index: &KeyIndex, group_ids: &Vec<usize>, key: i32) -> usize {
    match index.lookup(key) {
        Some(ordinal) => group_ids[ordinal],
        None => 0,
    }
}

fn count_rows(
    rows: &Vec<(i32, i32)>,
    index: &KeyIndex,
    group_ids: &Vec<usize>,
    groups: usize,
) -> Vec<usize> {
    let mut counts = filled(groups, 0);
    for i in 0..rows.len() {
        let code = group_code(index, group_ids, rows[i].0);
        if code != 0 {
            counts[code - 1] += 1;
        }
    }
    counts
}

pub(crate) fn prefix_offsets(counts: &Vec<usize>) -> Vec<usize> {
    let mut offsets = Vec::new();
    let mut sum = 0;
    offsets.push(sum);
    for group in 0..counts.len() {
        sum += counts[group];
        offsets.push(sum);
    }
    offsets
}

fn scatter(
    rows: &Vec<(i32, i32)>,
    index: &KeyIndex,
    group_ids: &Vec<usize>,
    offsets: &Vec<usize>,
    groups: usize,
) -> Vec<i32> {
    let mut values = Vec::new();
    for _ in 0..offsets[groups] {
        values.push(0);
    }
    let mut positions = Vec::new();
    for group in 0..groups {
        positions.push(offsets[group]);
    }
    for i in 0..rows.len() {
        let row = rows[i];
        let code = group_code(index, group_ids, row.0);
        if code != 0 {
            let group = code - 1;
            let position = positions[group];
            values[position] = row.1;
            let next_position = position + 1;
            positions[group] = next_position;
        }
    }
    values
}

pub(crate) fn group_column(
    rows: &Vec<(i32, i32)>,
    index: &KeyIndex,
    group_ids: &Vec<usize>,
    groups: usize,
) -> GroupColumn {
    let counts = count_rows(rows, index, group_ids, groups);
    let offsets = prefix_offsets(&counts);
    let values = scatter(rows, index, group_ids, &offsets, groups);
    GroupColumn { offsets, values }
}

/// Exact star-join semijoin reduction, then contiguous payload groups for live keys.
pub fn build_plan(inputs: &Vec<Vec<(i32, i32)>>) -> JoinPlan {
    assert!(inputs.len() >= 2);
    let (index, distinct, seed) = choose_seed(inputs);
    let order = reduction_order(inputs, &distinct);
    let (group_ids, groups, survivors) = reduce(inputs, &index, &order);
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
        distinct_keys: distinct,
        reduction_order: order,
        surviving_keys: survivors,
    }
}
