#[path="original.rs"] mod original;
#[path="proposed.rs"] mod proposed;
fn outcome(f: fn(&mut Vec<usize>, i32, usize), key:i32, ordinal:usize) -> (Vec<usize>, Result<(),String>) {
 let mut v=vec![9];
 let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||f(&mut v,key,ordinal))).map_err(|e|if let Some(s)=e.downcast_ref::<String>(){s.clone()}else if let Some(s)=e.downcast_ref::<&str>(){s.to_string()}else{String::from("unknown panic")});
 (v,result)
}
#[test] fn preserve_values_overflow_bounds_and_order() {
 for key in [0,1,-1,i32::MIN,i32::MAX] {
  for ordinal in [0,5,usize::MAX-1,usize::MAX] {
   assert_eq!(outcome(original::repro,key,ordinal),outcome(proposed::repro,key,ordinal));
  }
 }
 assert_eq!(outcome(proposed::repro,0,5),(vec![6],Ok(())));
 assert!(outcome(proposed::repro,-1,usize::MAX).1.unwrap_err().contains("add with overflow"));
}
