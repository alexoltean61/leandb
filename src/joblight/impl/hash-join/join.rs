use super::table::{ChainTable, build};

/// Original relation indices ordered by post-filter size, with the probe last.
/// Tables stay in original relation order so query output columns need no permutation.
pub struct JoinPlan {
    order: Vec<usize>,
    tables: Vec<ChainTable>,
    probe: usize,
    empty: bool,
}

/// Build all but the largest relation. Empty joins need no hash tables.
pub fn build_plan(inputs: &Vec<Vec<(i32, i32)>>) -> JoinPlan {
    assert!(inputs.len() >= 2);
    let mut order = Vec::new();
    for i in 0..inputs.len() {
        order.push(i);
    }
    // At most five relations in JOB-light: insertion sort avoids a comparator
    // closure and keeps the planner concrete in the extracted Lean.
    for i in 1..order.len() {
        let selected = order[i];
        let mut j = i;
        while j > 0 && inputs[order[j - 1]].len() > inputs[selected].len() {
            order[j] = order[j - 1];
            j -= 1;
        }
        order[j] = selected;
    }
    let probe = order[order.len() - 1];
    let empty = inputs[order[0]].len() == 0;
    let mut tables = Vec::new();
    if !empty {
        for i in 0..inputs.len() {
            let table = if i == probe {
                ChainTable::new(0)
            } else {
                build(&inputs[i])
            };
            tables.push(table);
        }
    }
    JoinPlan {
        order,
        tables,
        probe,
        empty,
    }
}

/// A bucket can contain collisions and repeated keys; retain every full-key match.
pub fn matching_ids(table: &ChainTable, key: i32) -> Vec<i32> {
    let mut ids = Vec::new();
    let mut cursor = table.head(key);
    while let Some(index) = cursor {
        let entry = table.entry(index);
        if entry.key == key {
            ids.push(entry.value);
        }
        cursor = entry.next;
    }
    ids
}

/// Collect matches once per relation and consecutive probe-key run, before expanding their product.
/// Test the smallest build relation first, and allocate the group array only if
/// it matches. This avoids repeated bucket scans inside the output-product loops.
pub fn matching_groups(
    plan: &JoinPlan,
    key: i32,
    probe_rows: &Vec<(i32, i32)>,
    start: usize,
    end: usize,
) -> Option<Vec<Vec<i32>>> {
    let first = plan.order[0];
    let ids = matching_ids(&plan.tables[first], key);
    if ids.len() == 0 {
        return None;
    }
    let mut groups = Vec::new();
    for _ in 0..plan.order.len() {
        groups.push(Vec::new());
    }
    groups[first] = ids;
    let mut rank = 1;
    let mut matched = true;
    while matched && rank < plan.order.len() - 1 {
        let relation = plan.order[rank];
        let ids = matching_ids(&plan.tables[relation], key);
        matched = ids.len() > 0;
        groups[relation] = ids;
        rank += 1;
    }
    if matched {
        let mut ids = Vec::new();
        for i in start..end {
            ids.push(probe_rows[i].1);
        }
        groups[plan.probe] = ids;
        Some(groups)
    } else {
        None
    }
}

/// Consecutive equal probe keys share the same hash lookups. Inputs need not be
/// sorted: a key appearing again later forms another independently emitted run.
pub fn probe_run_end(rows: &Vec<(i32, i32)>, start: usize) -> usize {
    let key = rows[start].0;
    let mut end = start + 1;
    while end < rows.len() && rows[end].0 == key {
        end += 1;
    }
    end
}

/// Yield the next complete matching group. No intermediate join is materialized.
/// Keep the search state explicit rather than using an outer-loop `continue`,
/// which the pinned Aeneas control-flow reconstruction cannot always translate.
pub fn next_group(
    inputs: &Vec<Vec<(i32, i32)>>,
    plan: &JoinPlan,
    position: &mut usize,
) -> Option<Vec<Vec<i32>>> {
    if plan.empty {
        return None;
    }
    let mut found = None;
    let mut searching = true;
    while searching && *position < inputs[plan.probe].len() {
        let start = *position;
        let row = inputs[plan.probe][start];
        let end = probe_run_end(&inputs[plan.probe], start);
        *position = end;
        match matching_groups(plan, row.0, &inputs[plan.probe], start, end) {
            Some(groups) => {
                found = Some(groups);
                searching = false;
            }
            None => {}
        }
    }
    found
}
