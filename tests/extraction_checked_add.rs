#[path = "../.formalising/extraction/joblight/optimized/mwe/checked-add/original.rs"]
mod original;
#[path = "../.formalising/extraction/joblight/optimized/mwe/checked-add/proposed.rs"]
mod proposed;

fn outcome(
    assign: fn(&mut Vec<usize>, usize, usize),
    group: usize,
    position: usize,
) -> (Vec<usize>, Result<(), String>) {
    let mut values = vec![9];
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        assign(&mut values, group, position);
    }))
    .map_err(|payload| {
        if let Some(text) = payload.downcast_ref::<String>() {
            text.clone()
        } else if let Some(text) = payload.downcast_ref::<&str>() {
            text.to_string()
        } else {
            "non-string panic".to_string()
        }
    });
    (values, result)
}

#[test]
fn temporary_preserves_values_overflow_bounds_and_failure_order() {
    for (group, position) in [(0, 5), (0, usize::MAX), (3, 5), (3, usize::MAX)] {
        assert_eq!(
            outcome(original::assign, group, position),
            outcome(proposed::assign, group, position)
        );
    }
    assert_eq!(outcome(proposed::assign, 0, 5), (vec![6], Ok(())));
    let (_, result) = outcome(proposed::assign, 3, usize::MAX);
    assert!(result.unwrap_err().contains("add with overflow"));
}
