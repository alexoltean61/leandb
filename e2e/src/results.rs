use crate::Result;
use serde::Serialize;
use std::{
  fs,
  path::{Path, PathBuf},
  time::{SystemTime, UNIX_EPOCH},
};

#[derive(Serialize)]
struct Parameters {
  workload: &'static str,
  implementation: crate::queries::Implementation,
  data_dir: PathBuf,
  queries: Vec<u8>,
  limit_per_table: Option<usize>,
  exclude_null_production_year: bool,
  #[serde(skip_serializing_if = "Option::is_none")]
  input_layout: Option<&'static str>,
}

#[derive(Serialize)]
struct QueryTiming {
  query: u8,
  rows: usize,
  execution_seconds: f64,
  load_seconds: f64,
}

#[derive(Serialize)]
pub struct Report {
  #[serde(skip)]
  path: PathBuf,
  parameters: Parameters,
  status: &'static str,
  total_queries: usize,
  executed_queries: usize,
  current_query: Option<u8>,
  load_seconds: Option<f64>,
  queries: Vec<QueryTiming>,
  error: Option<String>,
}

impl Report {
  pub fn new(
    directory: &Path,
    data: &Path,
    queries: &[u8],
    limit: Option<usize>,
    implementation: crate::queries::Implementation,
    input_layout: Option<&'static str>,
  ) -> Result<Self> {
    let data_dir = data.canonicalize().map_err(|error| {
      format!(
        "cannot access IMDb data directory {}: {error}. Run scripts/data/download-imdb.sh or pass --data-dir PATH",
        data.display()
      )
    })?;
    let workload = "joblight";
    let sample = limit.map_or("full".to_owned(), |n| format!("limited-{n}"));
    let directory = directory
      .join(workload)
      .join(implementation.as_str())
      .join(sample);
    fs::create_dir_all(&directory)?;
    let query_label = if queries == (1..=70).collect::<Vec<_>>() {
      "all".to_owned()
    } else {
      queries
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join("-")
    };
    let run_id = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let path = directory.join(format!("queries-{query_label}_{run_id}.json"));
    let report = Self {
      path,
      parameters: Parameters {
        workload,
        implementation,
        data_dir,
        queries: queries.to_vec(),
        limit_per_table: limit,
        exclude_null_production_year: true,
        input_layout,
      },
      status: "loading",
      total_queries: queries.len(),
      executed_queries: 0,
      current_query: None,
      load_seconds: None,
      queries: Vec::new(),
      error: None,
    };
    report.save()?;
    eprintln!("results: {}", report.path.display());
    Ok(report)
  }

  pub fn start_query(&mut self, query: u8) -> Result<()> {
    self.status = "running";
    self.current_query = Some(query);
    self.save()
  }

  pub fn record_query(
    &mut self,
    query: u8,
    rows: usize,
    seconds: f64,
    load_seconds: f64,
  ) -> Result<()> {
    *self.load_seconds.get_or_insert(0.0) += load_seconds;
    self.queries.push(QueryTiming {
      query,
      rows,
      execution_seconds: seconds,
      load_seconds,
    });
    self.executed_queries = self.queries.len();
    self.current_query = None;
    self.save()
  }

  pub fn finish(&mut self, error: Option<String>) -> Result<()> {
    self.status = if error.is_some() {
      "failed"
    } else {
      "completed"
    };
    self.error = error;
    self.current_query = None;
    self.save()
  }

  fn save(&self) -> Result<()> {
    // Replace the file atomically so readers always see complete JSON.
    let temporary = self.path.with_extension("json.tmp");
    fs::write(&temporary, serde_json::to_string_pretty(self)? + "\n")?;
    fs::rename(temporary, &self.path)?;
    Ok(())
  }
}
