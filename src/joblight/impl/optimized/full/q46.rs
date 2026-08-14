use super::super::q46::query;
use crate::schema::{Db, RowTMiMiIdxCi};

pub fn q46(db: &Db) -> Vec<RowTMiMiIdxCi> {
    query::<3, 101, 2008, 2014>(db)
}
