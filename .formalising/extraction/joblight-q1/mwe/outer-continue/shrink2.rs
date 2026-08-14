pub fn next_group(inputs: &Vec<Vec<(i32, i32)>>, positions: &mut Vec<usize>) -> Option<()> {
    loop {
        for r in 0..inputs.len() {
            if positions[r] == inputs[r].len() { return None; }
        }
        let mut aligned = true;
        for r in 0..inputs.len() {
            if positions[r] == inputs[r].len() { return None; }
            if inputs[r][positions[r]].0 != 0 { aligned = false; }
        }
        if aligned { return Some(()); }
    }
}
