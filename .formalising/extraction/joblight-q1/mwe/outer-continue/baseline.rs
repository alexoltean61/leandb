pub fn next_group(
    inputs: &Vec<Vec<(i32, i32)>>,
    positions: &mut Vec<usize>,
) -> Option<Vec<(usize, usize)>> {
    if inputs.is_empty() {
        return None;
    }
    loop {
        for r in 0..inputs.len() {
            if positions[r] == inputs[r].len() {
                return None;
            }
        }
        let mut key = inputs[0][positions[0]].0;
        for r in 1..inputs.len() {
            if inputs[r][positions[r]].0 > key {
                key = inputs[r][positions[r]].0;
            }
        }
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
