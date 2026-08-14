#[path = "original-merge.rs"]
#[allow(dead_code)]
mod before;
#[path = "proposed-merge.rs"]
#[allow(dead_code)]
mod after;

fn next_random(state: &mut u64) -> u32 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    (*state >> 32) as u32
}

fn main() {
    let mut state = 42;
    let mut calls = 0;
    for arity in 0..=5 {
        for case in 0..2000 {
            let mut inputs = Vec::new();
            for _ in 0..arity {
                let size = (next_random(&mut state) % 17) as usize;
                let mut input = Vec::new();
                for _ in 0..size {
                    let key = match next_random(&mut state) % 11 {
                        0 => i32::MIN,
                        1 => i32::MAX,
                        k => k as i32 - 6,
                    };
                    input.push((key, (next_random(&mut state) % 5) as i32));
                }
                input.sort_unstable();
                inputs.push(input);
            }
            // Include nonzero cursors, including cursors already at the end.
            let mut left = Vec::new();
            for input in &inputs {
                left.push(if case % 2 == 0 { 0 } else {
                    next_random(&mut state) as usize % (input.len() + 1)
                });
            }
            let mut right = left.clone();
            loop {
                let old = before::next_group(&inputs, &mut left);
                let new = after::next_group(&inputs, &mut right);
                assert_eq!(old, new, "arity {arity}, case {case}");
                assert_eq!(left, right, "cursor state, arity {arity}, case {case}");
                calls += 1;
                if old.is_none() {
                    break;
                }
            }
        }
    }
    println!("12,000 inputs (arities 0..5), {calls} calls: identical key groups and cursor states");
}
