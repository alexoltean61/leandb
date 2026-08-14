use joblight::hash_join::join::{build_plan, next_group};

fn products(groups: &[Vec<i32>], prefix: &mut Vec<i32>, out: &mut Vec<Vec<i32>>) {
    if let Some((first, rest)) = groups.split_first() {
        for value in first {
            prefix.push(*value);
            products(rest, prefix, out);
            prefix.pop();
        }
    } else {
        out.push(prefix.clone());
    }
}

fn actual(inputs: &Vec<Vec<(i32, i32)>>) -> Vec<Vec<i32>> {
    let plan = build_plan(inputs);
    let mut position = 0;
    let mut rows = Vec::new();
    while let Some(groups) = next_group(inputs, &plan, &mut position) {
        products(&groups, &mut Vec::new(), &mut rows);
    }
    // Exhausted cursors stay exhausted.
    assert!(next_group(inputs, &plan, &mut position).is_none());
    rows.sort_unstable();
    rows
}

fn expected(inputs: &[Vec<(i32, i32)>]) -> Vec<Vec<i32>> {
    let mut rows = Vec::new();
    for &(key, value) in &inputs[0] {
        let mut groups = vec![vec![value]];
        for input in &inputs[1..] {
            groups.push(
                input
                    .iter()
                    .filter(|row| row.0 == key)
                    .map(|row| row.1)
                    .collect(),
            );
        }
        products(&groups, &mut Vec::new(), &mut rows);
    }
    rows.sort_unstable();
    rows
}

#[test]
fn two_to_five_inputs_and_every_probe_position_preserve_column_order_and_bags() {
    for arity in 2..=5 {
        for largest in 0..arity {
            let mut inputs = Vec::new();
            for relation in 0..arity {
                let id = relation as i32 * 10;
                let mut rows = vec![(7, id), (i32::MIN, id + 1), (7, id + 2), (i32::MAX, id + 3)];
                if relation == largest {
                    rows.extend([(7, id + 2), (0, id + 4), (i32::MIN, id + 1)]);
                }
                inputs.push(rows);
            }
            assert_eq!(
                actual(&inputs),
                expected(&inputs),
                "arity={arity}, probe={largest}"
            );
            for empty in 0..arity {
                let mut with_empty = inputs.clone();
                with_empty[empty].clear();
                assert!(actual(&with_empty).is_empty());
            }
        }
    }
}

#[test]
fn missing_keys_are_skipped_and_later_probe_matches_are_not_lost() {
    // Build rows 0/2 collide in a two-bucket table; unequal keys must not join.
    let inputs = vec![
        vec![(0, 10), (2, 20)],
        vec![(2, 30), (4, 40), (2, 31)],
        vec![(4, 50), (0, 51), (2, 52), (-1, 53), (2, 54)],
    ];
    assert_eq!(
        actual(&inputs),
        vec![
            vec![20, 30, 52],
            vec![20, 30, 54],
            vec![20, 31, 52],
            vec![20, 31, 54]
        ]
    );
}

#[test]
fn equal_key_runs_share_one_group_and_nonadjacent_repeats_are_retained() {
    let inputs = vec![
        vec![(7, 10), (-1, 11)],
        vec![(7, 20), (7, 21), (7, 22), (-1, 23), (7, 24)],
    ];
    let plan = build_plan(&inputs);
    let mut position = 0;
    let first = next_group(&inputs, &plan, &mut position).unwrap();
    assert_eq!(first, vec![vec![10], vec![20, 21, 22]]);
    assert_eq!(position, 3);
    assert_eq!(
        next_group(&inputs, &plan, &mut position).unwrap(),
        vec![vec![11], vec![23]]
    );
    assert_eq!(
        next_group(&inputs, &plan, &mut position).unwrap(),
        vec![vec![10], vec![24]]
    );
    assert!(next_group(&inputs, &plan, &mut position).is_none());
    assert_eq!(actual(&inputs), expected(&inputs));
}
