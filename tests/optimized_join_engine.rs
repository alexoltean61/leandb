use joblight::optimized::index::KeyIndex;
use joblight::optimized::join::build_plan;

fn product(groups: &[Vec<i32>], prefix: &mut Vec<i32>, rows: &mut Vec<Vec<i32>>) {
    if let Some((first, rest)) = groups.split_first() {
        for value in first {
            prefix.push(*value);
            product(rest, prefix, rows);
            prefix.pop();
        }
    } else {
        rows.push(prefix.clone());
    }
}

fn actual(inputs: &Vec<Vec<(i32, i32)>>) -> Vec<Vec<i32>> {
    let plan = build_plan(inputs);
    let mut rows = Vec::new();
    for group in 0..plan.groups {
        let groups: Vec<_> = plan
            .columns
            .iter()
            .map(|column| column.values[column.offsets[group]..column.offsets[group + 1]].to_vec())
            .collect();
        product(&groups, &mut Vec::new(), &mut rows);
    }
    rows.sort_unstable();
    rows
}

fn expected(inputs: &Vec<Vec<(i32, i32)>>) -> Vec<Vec<i32>> {
    let mut rows = Vec::new();
    for &(key, value) in &inputs[0] {
        let mut groups = vec![vec![value]];
        for input in &inputs[1..] {
            groups.push(input.iter().filter(|r| r.0 == key).map(|r| r.1).collect());
        }
        product(&groups, &mut Vec::new(), &mut rows);
    }
    rows.sort_unstable();
    rows
}

#[test]
fn key_index_handles_dense_keys_and_sparse_collision_chains() {
    let dense = KeyIndex::new(&vec![(0, 1), (3, 2), (3, 3)]);
    assert!(dense.is_dense());
    assert_eq!(dense.len(), 2);
    assert_ne!(dense.lookup(0), dense.lookup(3));
    for key in [-1, 1, 4, i32::MAX] {
        assert_eq!(dense.lookup(key), None);
    }
    let sparse = KeyIndex::new(&vec![(-1, 1), (3, 2), (7, 3), (i32::MIN, 4)]);
    assert!(!sparse.is_dense());
    assert_eq!(sparse.len(), 4);
    for key in [-1, 3, 7, i32::MIN] {
        assert!(sparse.lookup(key).is_some());
    }
    for key in [0, 11, i32::MAX] {
        assert_eq!(sparse.lookup(key), None);
    }
    let wide = KeyIndex::new(&vec![(i32::MAX, 0), (0, 1)]);
    assert!(!wide.is_dense());
    assert!(wide.lookup(i32::MAX).is_some());
}

#[test]
fn semijoin_intersection_prunes_dead_keys_and_retains_duplicate_payloads() {
    let inputs = vec![
        vec![(1, 10), (1, 10), (2, 11), (3, 12)],
        vec![(1, 20), (2, 21)],
        vec![(1, 30), (3, 31)],
    ];
    let plan = build_plan(&inputs);
    assert_eq!(plan.groups, 1);
    assert_eq!(plan.distinct_keys, vec![3, 2, 2]);
    assert_eq!(plan.reduction_order, vec![1, 2, 0]);
    assert_eq!(plan.surviving_keys, vec![2, 1, 1]);
    assert_eq!(
        plan.columns
            .iter()
            .map(|c| c.values.len())
            .collect::<Vec<_>>(),
        vec![2, 1, 1]
    );
    assert_eq!(actual(&inputs), vec![vec![10, 20, 30], vec![10, 20, 30]]);
}

#[test]
fn seed_uses_distinct_keys_not_just_row_counts() {
    let inputs = vec![vec![(7, 10); 10], vec![(7, 20), (8, 21)]];
    let plan = build_plan(&inputs);
    assert_eq!(plan.seed_relation, 0);
    assert_eq!(plan.distinct_keys, vec![1, 2]);
    assert_eq!(actual(&inputs), expected(&inputs));
}

#[test]
fn two_to_five_relations_dense_sparse_permutations_and_empty_inputs() {
    for arity in 2..=5 {
        for key in [7, -1, i32::MIN, i32::MAX] {
            for selective in 0..arity {
                let mut inputs = Vec::new();
                for relation in 0..arity {
                    let id = relation as i32 * 10;
                    let mut input = vec![(key, id), (key, id + 1)];
                    if relation != selective {
                        input.extend([(0, id + 2), (1, id + 3), (key, id)]);
                    }
                    inputs.push(input);
                }
                assert_eq!(actual(&inputs), expected(&inputs));
                for empty in 0..arity {
                    let mut inputs = inputs.clone();
                    inputs[empty].clear();
                    assert!(actual(&inputs).is_empty());
                }
            }
        }
    }
}
