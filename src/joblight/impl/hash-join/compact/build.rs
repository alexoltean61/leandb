use std::{collections::BTreeMap, env, fmt::Write, fs, path::Path};

type Projection = BTreeMap<&'static str, Vec<&'static str>>;

const SQL: &str = include_str!("../../../joblight_no_agg.sql");
const TABLES: &[(&str, &str, &str)] = &[
  ("title", "titles", "Title"),
  ("cast_info", "cast_infos", "CastInfo"),
  ("movie_companies", "movie_companies", "MovieCompanies"),
  ("movie_info", "movie_infos", "MovieInfo"),
  ("movie_info_idx", "movie_info_idxs", "MovieInfoIdx"),
  ("movie_keyword", "movie_keywords", "MovieKeyword"),
];

fn projection(sql: &'static str) -> Projection {
  let (select, from_where) = sql.split_once(" FROM ").expect("SQL FROM");
  let (from, predicates) = from_where.split_once(" WHERE ").expect("SQL WHERE");
  let aliases: BTreeMap<_, _> = from
    .split(',')
    .map(|relation| {
      let mut words = relation.split_whitespace();
      let table = words.next().expect("SQL table");
      let alias = words.next().expect("SQL alias");
      assert!(words.next().is_none() && TABLES.iter().any(|&(name, _, _)| name == table));
      (alias, table)
    })
    .collect();
  let mut projection = Projection::new();
  for expression in [select, predicates] {
    for token in expression.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
      if let Some((alias, column)) = token.split_once('.') {
        projection.entry(aliases[alias]).or_default().push(column);
      }
    }
  }
  for columns in projection.values_mut() {
    columns.sort_unstable();
    columns.dedup();
  }
  assert!(aliases.values().all(|table| projection.contains_key(table)));
  projection
}

fn render_shape(code: &mut String, shape: usize, projection: &Projection) {
  writeln!(code, "mod shape_{shape} {{\n  pub mod schema {{").unwrap();
  writeln!(code, "    pub use joblight::schema::*;").unwrap();
  for &(table, _, record) in TABLES {
    if let Some(columns) = projection.get(table) {
      writeln!(code, "    pub struct {record} {{").unwrap();
      for column in columns {
        writeln!(code, "      pub {column}: i32,").unwrap();
      }
      writeln!(code, "    }}").unwrap();
    }
  }
  writeln!(code, "    pub struct Db {{").unwrap();
  for &(table, field, record) in TABLES {
    if projection.contains_key(table) {
      writeln!(code, "      pub {field}: Vec<{record}>,").unwrap();
    }
  }
  writeln!(code, "    }}\n  }}\n  use schema::*;").unwrap();
  writeln!(
    code,
    "  pub fn load<S: super::Source>(source: &mut S) -> Result<Db, S::Error> {{\n    Ok(Db {{"
  )
  .unwrap();
  for &(table, field, record) in TABLES {
    if let Some(columns) = projection.get(table) {
      let names = columns.join(", ");
      writeln!(
        code,
        "      {field}: source.read({table:?}, {columns:?}, |[{names}]| {record} {{ {names} }})?,"
      )
      .unwrap();
    }
  }
  writeln!(code, "    }})\n  }}\n}}").unwrap();
}

fn main() {
  println!("cargo:rerun-if-changed=../../../joblight_no_agg.sql");
  for dependency in ["../mod.rs", "../join.rs", "../table.rs"] {
    println!("cargo:rerun-if-changed={dependency}");
  }
  let directory = Path::new("..").canonicalize().unwrap();
  let projections: Vec<_> = SQL
    .lines()
    .filter(|line| !line.trim().is_empty())
    .map(projection)
    .collect();
  let mut shapes = Vec::new();
  let mut queries = BTreeMap::new();
  let mut sources: Vec<_> = fs::read_dir(directory)
    .unwrap()
    .map(|entry| entry.unwrap().path())
    .filter(|path| {
      path.extension().is_some_and(|extension| extension == "rs")
        && path.file_stem().unwrap().to_str().unwrap().starts_with('q')
    })
    .collect();
  sources.sort();
  let mut code = String::new();
  for path in sources {
    println!("cargo:rerun-if-changed={}", path.display());
    let module = path.file_stem().unwrap().to_str().unwrap();
    let source = fs::read_to_string(&path).unwrap();
    let numbers: Vec<usize> = source
      .lines()
      .filter_map(|line| {
        line
          .strip_prefix("pub fn q")?
          .split_once('(')?
          .0
          .parse()
          .ok()
      })
      .collect();
    let fields = &projections[numbers[0] - 1];
    assert!(
      numbers
        .iter()
        .all(|&query| &projections[query - 1] == fields),
      "{module} has multiple projections"
    );
    let shape = shapes
      .iter()
      .position(|&known| known == fields)
      .unwrap_or_else(|| {
        let next = shapes.len();
        render_shape(&mut code, next, fields);
        shapes.push(fields);
        next
      });
    let helper = if module == "q1" { "table" } else { "join" };
    writeln!(code, "mod {module} {{\n  use super::shape_{shape}::schema;\n  use joblight::hash_join::{helper};\n  #[path = {:?}]\n  pub mod query;\n}}", path).unwrap();
    for query in numbers {
      assert!(queries.insert(query, (module.to_owned(), shape)).is_none());
    }
  }
  assert!(queries.keys().copied().eq(1..=projections.len()));

  writeln!(code, "enum Data {{").unwrap();
  for shape in 0..shapes.len() {
    writeln!(code, "  Shape{shape}(shape_{shape}::schema::Db),").unwrap();
  }
  writeln!(code, "}}\npub struct Input(Data);\nimpl Input {{").unwrap();
  writeln!(code, "  pub fn load<S: Source>(query: u8, source: &mut S) -> Result<Self, S::Error> {{\n    Ok(Self(match query {{").unwrap();
  for (&query, (_, shape)) in &queries {
    writeln!(
      code,
      "      {query} => Data::Shape{shape}(shape_{shape}::load(source)?),"
    )
    .unwrap();
  }
  writeln!(
    code,
    "      _ => unreachable!(\"invalid JOB-light query\"),\n    }}))\n  }}"
  )
  .unwrap();
  writeln!(
    code,
    "  pub fn run(&self, query: u8) -> usize {{\n    match (&self.0, query) {{"
  )
  .unwrap();
  for (&query, (module, shape)) in &queries {
    writeln!(
      code,
      "      (Data::Shape{shape}(db), {query}) => {module}::query::q{query}(db).len(),"
    )
    .unwrap();
  }
  writeln!(
    code,
    "      _ => unreachable!(\"input projection does not match the query\"),\n    }}\n  }}\n}}"
  )
  .unwrap();
  fs::write(
    Path::new(&env::var_os("OUT_DIR").unwrap()).join("catalog.rs"),
    code,
  )
  .unwrap();
}
