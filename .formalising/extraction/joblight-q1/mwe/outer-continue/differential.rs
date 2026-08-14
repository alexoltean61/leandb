mod before { include!("baseline.rs"); }
mod after { include!("candidate.rs"); }

fn check(inputs: &Vec<Vec<(i32, i32)>>, initial: &Vec<usize>, cases: &mut usize) {
    let mut a = initial.clone();
    let mut b = initial.clone();
    let limit = inputs.iter().map(|x| x.len()).sum::<usize>() + 2;
    for _ in 0..limit {
        let expected = before::next_group(inputs, &mut a);
        let actual = after::next_group(inputs, &mut b);
        assert_eq!(actual, expected, "group mismatch inputs={inputs:?} initial={initial:?}");
        assert_eq!(b, a, "cursor mismatch inputs={inputs:?} initial={initial:?}");
        if actual.is_none() {
            *cases += 1;
            return;
        }
        // Group endpoints encode exact duplicate multiplicities; each range must be nonempty.
        for (r, &(lo, hi)) in actual.as_ref().unwrap().iter().enumerate() {
            assert!(lo < hi && hi <= inputs[r].len());
            assert!(inputs[r][lo..hi].iter().all(|row| row.0 == inputs[r][lo].0));
        }
    }
    panic!("did not terminate inputs={inputs:?} initial={initial:?}");
}

fn make_rows(keys: &mut Vec<i32>, next: i32, rows: &mut Vec<Vec<(i32, i32)>>) {
    rows.push(keys.iter().enumerate().map(|(i, &key)| (key, i as i32)).collect());
    if keys.len() == 3 { return; }
    for key in next..=1 {
        keys.push(key);
        make_rows(keys, key, rows);
        keys.pop();
    }
}

fn enumerate(rows: &Vec<Vec<(i32, i32)>>, arity: usize, inputs: &mut Vec<Vec<(i32, i32)>>,
             positions: &mut Vec<usize>, cases: &mut usize) {
    if inputs.len() == arity {
        check(inputs, positions, cases);
        return;
    }
    for row in rows {
        inputs.push(row.clone());
        for position in 0..=row.len() {
            positions.push(position);
            enumerate(rows, arity, inputs, positions, cases);
            positions.pop();
        }
        inputs.pop();
    }
}

fn random(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
    *seed
}

fn main() {
    let mut rows = Vec::new();
    make_rows(&mut Vec::new(), -1, &mut rows);
    let mut cases = 0;
    check(&Vec::new(), &Vec::new(), &mut cases);
    for arity in 1..=3 {
        enumerate(&rows, arity, &mut Vec::new(), &mut Vec::new(), &mut cases);
    }
    let exhaustive = cases;
    let mut seed = 0x4a4f424c49474854;
    for arity in 4..=5 {
        for _ in 0..20_000 {
            let mut inputs = Vec::new();
            let mut positions = Vec::new();
            for r in 0..arity {
                let len = (random(&mut seed) % 31) as usize;
                let mut row = Vec::new();
                for i in 0..len {
                    row.push(((random(&mut seed) % 9) as i32 - 4, (r * 1000 + i) as i32));
                }
                row.sort_by_key(|x| x.0);
                positions.push((random(&mut seed) % (len as u64 + 1)) as usize);
                inputs.push(row);
            }
            check(&inputs, &positions, &mut cases);
        }
    }
    println!("PASS: {cases} cases ({exhaustive} exhaustive arity 0..3, 40000 deterministic random arity 4..5); exact groups and post-call cursors compared through exhaustion");
}
