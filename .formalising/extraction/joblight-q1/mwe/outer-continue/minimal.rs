pub fn nested_scan(n: usize) {
    if n == 0 { return; }
    loop {
        for r in 0..n {
            if r == 1 { return; }
        }
    }
}
