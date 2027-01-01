"""Session state, leaderboard storage, and responses for the browser."""
from dataclasses import dataclass, field
import os
from pathlib import Path
import sqlite3
import threading
from uuid import uuid4

from . import engine
from .bench import DEMO, Query, catalog, dataset_id
from .budget import Budget

STATE = Path(os.environ.get("DEMO_STATE", DEMO / ".state")).resolve()
BUDGET = Budget(STATE, engine.SETTINGS)
MODEL_EFFORTS = {model: engine.supported_efforts(model) for model in BUDGET.models}
if engine.EFFORT not in MODEL_EFFORTS[engine.MODEL]:
  raise ValueError("The default model must support the configured default effort.")

LOCK = threading.RLock()
SESSIONS = {}


@dataclass
class Revision:
  root: Path
  source: Path
  time: float | None = None
  diff: str = ""
  extraction: str = "unchecked"
  diagnostics: str = ""
  generated: Path | None = None
  result_check: str = "unchecked"
  proof: str = "unproved"
  proof_workspace: Path | None = None
  proof_prepared: bool = False


@dataclass
class Session:
  id: str
  query: Query
  name: str
  root: Path
  data_id: str
  lock: object = field(default_factory=threading.RLock)
  messages: list = field(default_factory=list)
  current: Revision | None = None
  pending: Revision | None = None
  failed_repair_diff: str = ""
  failed_benchmark: tuple[Revision, str] | None = None
  busy: str | None = None
  stage: str = ""
  baseline: float | None = None
  previous: float | None = None
  cancel: threading.Event | None = None
  rust_imported: bool = False
  model: str = engine.MODEL
  effort: str = engine.EFFORT

  @property
  def leaderboard_dataset(self):
    profile = "release-overflow-checks:compact-row" if self.query.benchmark == "joblight" else "release-overflow-checks"
    return f"{profile}:{self.data_id}"

  def message(self, who, text, *, verification=False):
    with self.lock:
      self.messages.append({"role": who, "text": text, "verification": verification})
      del self.messages[:-100]

  def step(self, text):
    with self.lock:
      if self.cancel is None or not self.cancel.is_set():
        self.stage = text


def open_database():
  STATE.mkdir(mode=0o700, parents=True, exist_ok=True)
  connection = sqlite3.connect(STATE / "leaderboard.sqlite3")
  connection.execute("""
    CREATE TABLE IF NOT EXISTS timings (
      dataset TEXT NOT NULL, session TEXT NOT NULL, revision TEXT NOT NULL,
      name TEXT NOT NULL, elapsed REAL NOT NULL, proved INTEGER NOT NULL DEFAULT 0,
      PRIMARY KEY (dataset, session, revision)
    )
  """)
  return connection


def publish_verified_timing(session, revision):
  with open_database() as db:
    db.execute("INSERT OR REPLACE INTO timings VALUES (?, ?, ?, ?, ?, 1)",
               (session.leaderboard_dataset, session.id, revision.root.name, session.name, revision.time))


def leaderboard(session):
  with open_database() as db:
    rows = db.execute("""
      SELECT name, elapsed FROM (
        SELECT name, elapsed, row_number() OVER (
          PARTITION BY session ORDER BY elapsed, revision
        ) AS place FROM timings WHERE dataset = ? AND proved = 1
      ) WHERE place = 1 ORDER BY elapsed, name LIMIT 10
    """, (session.leaderboard_dataset,)).fetchall()
  return [{"name": name, "milliseconds": elapsed, "proved": True} for name, elapsed in rows]


def activate(session, revision):
  with session.lock:
    if session.current is not None and session.current.extraction == "passed":
      session.previous = session.current.time
    session.current = revision
    session.pending = None
    session.failed_repair_diff = ""
    session.failed_benchmark = None


def create_session(benchmark, number, name):
  query = catalog().get((benchmark, number))
  if query is None:
    raise ValueError("Unknown benchmark query.")
  name = " ".join(name.split())[:36] or "Guest"
  ident = uuid4().hex
  session = Session(ident, query, name, STATE / "sessions" / ident, dataset_id(query))
  session.root.mkdir(mode=0o700, parents=True)
  with LOCK:
    SESSIONS[ident] = session
  return session


def find_session(ident):
  with LOCK:
    return SESSIONS.get(ident)


def preview_files(session):
  """Map the active Rust and Lean preview names to revision files."""
  files = {}
  revision = session.current
  if revision and revision.source.is_file() and revision.source.resolve() == revision.source:
    files[revision.source.name] = revision.source
  if revision and revision.generated:
    files["Generated.lean"] = revision.generated
  if revision and revision.proof_workspace:
    workspace = revision.proof_workspace
    target = workspace / "lean" / session.query.proof_target
    for name in ("Spec.lean", "Contract.lean"):
      path = target / name
      if path.is_file() and path.resolve() == path:
        files[name] = path
    runs = sorted((workspace / "results/proof-runs").glob("**/candidate"))
    latest = runs[-1] if runs else None
    for base in ([target, latest] if latest else [target]):
      paths = [base / "Correctness.lean", *(base / "Auxs").rglob("*.lean")]
      for path in paths:
        if path.is_file() and path.resolve() == path:
          name = path.relative_to(base).as_posix()
          if name == "Correctness.lean" and base == latest and revision.proof == "counterexample":
            name = "Counterexample.lean"
          files[name] = path
  return files


def snapshot(session):
  with session.lock:
    revision = session.current
    checked = session.pending or revision
    files = preview_files(session)
    proof_file_lines = {}
    for name, path in files.items():
      if name != "Correctness.lean" and not name.startswith("Auxs/"):
        continue
      try:
        with path.open("rb") as source:
          proof_file_lines[name] = sum(1 for _ in source)
      except OSError:
        pass
    return {
      "id": session.id, "name": session.name, "benchmark": session.query.benchmark,
      "budget": BUDGET.snapshot(session.id),
      "model": session.model, "effort": session.effort, "efforts": MODEL_EFFORTS[session.model],
      "query": session.query.number, "sql": session.query.sql,
      "baseline": session.baseline, "previous": session.previous,
      "current": revision.time if revision else None,
      "rustImported": session.rust_imported,
      "leaderboard": leaderboard(session), "messages": session.messages[:],
      "busy": session.busy, "stage": session.stage, "diff": revision.diff if revision else "",
      "repairDiff": session.pending.diff if session.pending else session.failed_repair_diff,
      "canStop": session.cancel is not None and not session.cancel.is_set(),
      "extraction": revision.extraction if revision else "unchecked",
      "resultCheck": checked.result_check if checked else "unchecked",
      "resultCheckAvailable": bool(checked and checked.extraction == "passed"),
      "repairReady": session.pending is not None,
      "proof": revision.proof if revision else "unproved", "proofAvailable": session.query.benchmark == "joblight",
      "proofPrepared": bool(revision and revision.proof_prepared),
      "files": sorted(files), "proofFileLines": proof_file_lines,
      "correctnessLines": proof_file_lines.get("Correctness.lean"),
    }
