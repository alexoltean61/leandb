pub fn next_group(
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
