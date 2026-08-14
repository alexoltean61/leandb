//! Hash joins specialized to the columns referenced by each JOB-light query.

pub trait Source {
  type Error;

  fn read<T, const N: usize>(
    &mut self,
    table: &str,
    columns: [&str; N],
    row: impl Fn([i32; N]) -> T,
  ) -> Result<Vec<T>, Self::Error>;
}

include!(concat!(env!("OUT_DIR"), "/catalog.rs"));
