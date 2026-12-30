fn original(values: &mut Vec<usize>, group: usize, position: usize) {
  values[group] = position + 1;
}

fn proposed(values: &mut Vec<usize>, group: usize, position: usize) {
  let next_position = position + 1;
  values[group] = next_position;
}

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
      outcome(original, group, position),
      outcome(proposed, group, position)
    );
  }
  assert_eq!(outcome(proposed, 0, 5), (vec![6], Ok(())));
  let (_, result) = outcome(proposed, 3, usize::MAX);
  assert!(result.unwrap_err().contains("add with overflow"));
}
