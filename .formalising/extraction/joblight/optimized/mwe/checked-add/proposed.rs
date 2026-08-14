pub fn assign(values: &mut Vec<usize>, group: usize, position: usize) {
    let next_position = position + 1;
    values[group] = next_position;
}
