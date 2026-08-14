//! Shared sorting and key-group alignment for the JOB-light star joins.
//!
//! Inputs contain (movie ID, result ID) projections sorted by movie ID. Each
//! input cursor only moves forward. Queries enumerate the Cartesian product of
//! the returned matching runs, preserving bag semantics without intermediate joins.

// Bottom-up merge sort of (join key, output ID) projections. Explicit loops keep
// this counterpart independent of the standard library's sorting internals.
pub(super) fn sort_by_movie_id(rows: &mut Vec<(i32, i32)>) {
    let len = rows.len();
    let mut buffer = Vec::new();
    for i in 0..len {
        buffer.push(rows[i]);
    }

    let mut width = 1;
    while width < len {
        let mut start = 0;
        while start < len {
            let mid = if width < len - start {
                start + width
            } else {
                len
            };
            let end = if width < len - mid { mid + width } else { len };
            let mut left = start;
            let mut right = mid;
            let mut out = start;
            while out < end {
                if left < mid && (right == end || rows[left].0 <= rows[right].0) {
                    buffer[out] = rows[left];
                    left += 1;
                } else {
                    buffer[out] = rows[right];
                    right += 1;
                }
                out += 1;
            }
            start = end;
        }
        for i in 0..len {
            rows[i] = buffer[i];
        }
        // Avoid overflowing when doubling the final run width.
        if width >= len - width {
            break;
        }
        width += width;
    }
}

/// Return the next equal-key run in every input and advance all cursors past it.
/// `positions` has one entry per input; callers initialize every entry to zero.
/// For the workload's fixed arities (2..=5), alignment takes linear total time
/// in the sorted input sizes. An empty input ends the join immediately.
pub(super) fn next_group(
    inputs: &Vec<Vec<(i32, i32)>>,
    positions: &mut Vec<usize>,
) -> Option<Vec<(usize, usize)>> {
    if inputs.len() == 0 {
        return None;
    }
    loop {
        if inputs_exhausted(inputs, positions) {
            return None;
        }
        let mut key = inputs[0][positions[0]].0;
        for r in 1..inputs.len() {
            if inputs[r][positions[r]].0 > key {
                key = inputs[r][positions[r]].0;
            }
        }
        let aligned = match align_to_key(inputs, positions, key) {
            None => return None,
            Some(aligned) => aligned,
        };
        if aligned {
            let mut groups = Vec::new();
            for r in 0..inputs.len() {
                let start = positions[r];
                while positions[r] < inputs[r].len() && inputs[r][positions[r]].0 == key {
                    positions[r] += 1;
                }
                groups.push((start, positions[r]));
            }
            return Some(groups);
        }
    }
}

fn inputs_exhausted(inputs: &Vec<Vec<(i32, i32)>>, positions: &Vec<usize>) -> bool {
    for r in 0..inputs.len() {
        if positions[r] == inputs[r].len() {
            return true;
        }
    }
    false
}

fn align_to_key(inputs: &Vec<Vec<(i32, i32)>>, positions: &mut Vec<usize>, key: i32) -> Option<bool> {
    let mut aligned = true;
    for r in 0..inputs.len() {
        while positions[r] < inputs[r].len() && inputs[r][positions[r]].0 < key {
            positions[r] += 1;
        }
        if positions[r] == inputs[r].len() {
            return None;
        }
        if inputs[r][positions[r]].0 != key {
            aligned = false;
        }
    }
    Some(aligned)
}
