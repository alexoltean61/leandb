pub fn nested_scans(n: usize, position: &mut usize) -> bool {
    if n == 0 { return false; }
    loop {
        for r in 0..n {
            if *position == r { return false; }
        }
        let mut aligned = true;
        for r in 0..n {
            while *position < r { *position += 1; }
            if *position == r { return false; }
            if *position != 0 { aligned = false; }
        }
        if aligned {
            for _ in 0..n { *position += 1; }
            return true;
        }
    }
}
