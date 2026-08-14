pub fn nested_scan(n: usize, position: usize) -> bool {
    if n == 0 { return false; }
    loop {
        let mut aligned = true;
        for r in 0..n {
            if position == r { return false; }
            if position != 0 { aligned = false; }
        }
        if aligned { return true; }
    }
}
