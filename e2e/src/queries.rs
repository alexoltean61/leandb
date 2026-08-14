use joblight::schema::Db;
use serde::Serialize;

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Implementation {
  NestedLoop,
  SortMerge,
  HashJoin,
  Optimized,
  #[serde(rename = "duckdb")]
  DuckDb,
}

impl Implementation {
  pub fn as_str(self) -> &'static str {
    match self {
      Self::NestedLoop => "nested-loop",
      Self::SortMerge => "sort-merge",
      Self::HashJoin => "hash-join",
      Self::Optimized => "optimized",
      Self::DuckDb => "duckdb",
    }
  }
}

// Both plans expose identical concrete query entry points and result types.
macro_rules! run_queries {
  ($plan:ident, $db:expr, $query:expr) => {{
    use joblight::$plan as implementation;
    match $query {
      1 => implementation::q1::q1($db).len(),
      2 => implementation::q2::q2($db).len(),
      3 => implementation::q3_4::q3($db).len(),
      4 => implementation::q3_4::q4($db).len(),
      5 => implementation::q5::q5($db).len(),
      6 => implementation::q6_8::q6($db).len(),
      7 => implementation::q6_8::q7($db).len(),
      8 => implementation::q6_8::q8($db).len(),
      9 => implementation::q9_11::q9($db).len(),
      10 => implementation::q9_11::q10($db).len(),
      11 => implementation::q9_11::q11($db).len(),
      12 => implementation::q12_14::q12($db).len(),
      13 => implementation::q12_14::q13($db).len(),
      14 => implementation::q12_14::q14($db).len(),
      15 => implementation::q15_and_17_18::q15($db).len(),
      16 => implementation::q16_and_19::q16($db).len(),
      17 => implementation::q15_and_17_18::q17($db).len(),
      18 => implementation::q15_and_17_18::q18($db).len(),
      19 => implementation::q16_and_19::q19($db).len(),
      20 => implementation::q20_22::q20($db).len(),
      21 => implementation::q20_22::q21($db).len(),
      22 => implementation::q20_22::q22($db).len(),
      23 => implementation::q23_25::q23($db).len(),
      24 => implementation::q23_25::q24($db).len(),
      25 => implementation::q23_25::q25($db).len(),
      26 => implementation::q26_27::q26($db).len(),
      27 => implementation::q26_27::q27($db).len(),
      28 => implementation::q28_29::q28($db).len(),
      29 => implementation::q28_29::q29($db).len(),
      30 => implementation::q30::q30($db).len(),
      31 => implementation::q31::q31($db).len(),
      32 => implementation::q32::q32($db).len(),
      33 => implementation::q33::q33($db).len(),
      34 => implementation::q34_and_36::q34($db).len(),
      35 => implementation::q35::q35($db).len(),
      36 => implementation::q34_and_36::q36($db).len(),
      37 => implementation::q37::q37($db).len(),
      38 => implementation::q38::q38($db).len(),
      39 => implementation::q39::q39($db).len(),
      40 => implementation::q40::q40($db).len(),
      41 => implementation::q41_and_43::q41($db).len(),
      42 => implementation::q42::q42($db).len(),
      43 => implementation::q41_and_43::q43($db).len(),
      44 => implementation::q44::q44($db).len(),
      45 => implementation::q45_and_47::q45($db).len(),
      46 => implementation::q46::q46($db).len(),
      47 => implementation::q45_and_47::q47($db).len(),
      48 => implementation::q48::q48($db).len(),
      49 => implementation::q49::q49($db).len(),
      50 => implementation::q50::q50($db).len(),
      51 => implementation::q51_52::q51($db).len(),
      52 => implementation::q51_52::q52($db).len(),
      53 => implementation::q53_55::q53($db).len(),
      54 => implementation::q53_55::q54($db).len(),
      55 => implementation::q53_55::q55($db).len(),
      56 => implementation::q56_57_and_66_67::q56($db).len(),
      57 => implementation::q56_57_and_66_67::q57($db).len(),
      58 => implementation::q58_and_60::q58($db).len(),
      59 => implementation::q59::q59($db).len(),
      60 => implementation::q58_and_60::q60($db).len(),
      61 => implementation::q61::q61($db).len(),
      62 => implementation::q62_and_70::q62($db).len(),
      63 => implementation::q63_64::q63($db).len(),
      64 => implementation::q63_64::q64($db).len(),
      65 => implementation::q65::q65($db).len(),
      66 => implementation::q56_57_and_66_67::q66($db).len(),
      67 => implementation::q56_57_and_66_67::q67($db).len(),
      68 => implementation::q68_69::q68($db).len(),
      69 => implementation::q68_69::q69($db).len(),
      70 => implementation::q62_and_70::q70($db).len(),
      _ => unreachable!("query validated by CLI"),
    }
  }};
}

pub fn run(db: &Db, query: u8, implementation: Implementation) -> usize {
  match implementation {
    Implementation::NestedLoop => run_queries!(nested_loop, db, query),
    Implementation::SortMerge => run_queries!(sort_merge, db, query),
    _ => unreachable!("implementation has a separate input path"),
  }
}

pub fn run_compact(db: &joblight::optimized::compact::q46::CompactDb) -> usize {
  joblight::optimized::compact::q46::q46_compact(db).len()
}

pub fn explain_compact(db: &joblight::optimized::compact::q46::CompactDb) {
  let plan = joblight::optimized::q46::prepare::<3, 101, 2008, 2014>(db);
  let retained: Vec<_> = plan
    .columns
    .iter()
    .map(|column| column.values.len())
    .collect();
  eprintln!(
    "optimized Q46 compact plan (0=title, 1=movie_info, 2=movie_info_idx, 3=cast_info): distinct={:?}, seed={}, dense={}, order={:?}, survivors={:?}, groups={}, retained={retained:?}",
    plan.distinct_keys,
    plan.seed_relation,
    plan.dense_lookup,
    plan.reduction_order,
    plan.surviving_keys,
    plan.groups,
  );
}
