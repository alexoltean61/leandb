#!/usr/bin/env python3
"""Serve the SIGMOD demo over a loopback HTTP port."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import logging
import mimetypes
import os
from pathlib import Path
import shutil
import sqlite3
import threading
from urllib.parse import parse_qs, urlsplit
from uuid import uuid4

from bench import DEMO, TPCH_SCALE, Query, catalog, dataset_id, prepare, rust_scaffold, setup_crate
from budget import Budget
import engine

STATIC = DEMO / "static"
STATIC_ASSETS = {
  "/": "index.html",
  "/app.js": "app.js",
  "/css/style.css": "css/style.css",
  "/css/branding.css": "css/branding.css",
  "/icons/unibuc-logo.jpg": "icons/unibuc-logo.jpg",
  "/icons/utn-logo.png": "icons/utn-logo.png",
  "/icons/duckdb-icon.png": "icons/duckdb-icon.png",
  "/fonts/dm-sans-regular.woff": "fonts/dm-sans-regular.woff",
  "/fonts/dm-sans-bold.woff": "fonts/dm-sans-bold.woff",
  "/fonts/DM-Sans-OFL.txt": "fonts/DM-Sans-OFL.txt",
}
STATE = Path(os.environ.get("DEMO_STATE", DEMO / ".state")).resolve()
BUDGET = Budget(STATE, engine.SETTINGS)
MODEL_EFFORTS = {model: engine.supported_efforts(model) for model in BUDGET.models}
if engine.EFFORT not in MODEL_EFFORTS[engine.MODEL]:
  raise ValueError("The default model must support the configured default effort.")
MODEL_ACTIONS = {"optimize", "repair", "prove"}
RUST_UPLOAD_LIMIT = 256 * 1024
LOCK = threading.RLock()
POOL = ThreadPoolExecutor(max_workers=3)
SESSIONS = {}


@dataclass
class Revision:
  root: Path
  source: Path
  time: float | None = None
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
  busy: str | None = None
  stage: str = ""
  baseline: float | None = None
  previous: float | None = None
  diff: str = ""
  cancel: threading.Event | None = None
  rust_imported: bool = False
  model: str = engine.MODEL
  effort: str = engine.EFFORT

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
               (session.data_id, session.id, revision.root.name, session.name, revision.time))


def leaderboard(session):
  with open_database() as db:
    rows = db.execute("""
      SELECT name, elapsed FROM (
        SELECT name, elapsed, row_number() OVER (
          PARTITION BY session ORDER BY elapsed, revision
        ) AS place FROM timings WHERE dataset = ? AND proved = 1
      ) WHERE place = 1 ORDER BY elapsed, name LIMIT 10
    """, (session.data_id,)).fetchall()
  return [{"name": name, "milliseconds": elapsed, "proved": True} for name, elapsed in rows]


def benchmark_data(session, cancel=None):
  cache = STATE / "datasets" / session.data_id
  metadata = cache / "metadata.json"
  with engine.build_slot(cancel):
    if not metadata.is_file():
      shutil.rmtree(cache, ignore_errors=True)
      schema, baseline = prepare(session.query, cache / "tables")
      temporary = cache / "metadata.tmp"
      temporary.write_text(json.dumps({"columns": schema, "baseline": baseline}))
      temporary.replace(metadata)
    details = json.loads(metadata.read_text())
  with session.lock:
    session.baseline = details["baseline"]
  return cache / "tables", details["columns"]


def create_revision(session, columns):
  root = session.root / "revisions" / uuid4().hex
  source = setup_crate(session.query, columns, root)
  return Revision(root, source)


def check_extraction(session, revision, *, cancel=None):
  engine.check_cancelled(cancel)
  session.step("Running Charon and Aeneas, then checking the generated Lean…")
  with session.lock:
    if revision.proof != "verified":
      revision.proof_workspace = None
      revision.proof_prepared = False
    revision.result_check = "unchecked"
  if session.query.benchmark == "joblight":
    layout = "optimized/compact" if session.query.native else "demo"
    report = (session.root / "results/extraction/joblight" / layout
              / f"q{session.query.number}" / revision.root.name)
  else:
    report = revision.root / "extraction-report"
  report.mkdir(parents=True, exist_ok=True)
  output = revision.root / "lean"
  shutil.rmtree(output, ignore_errors=True)
  revision.generated = None
  try:
    revision.generated = engine.extract(session.query, revision.root, output, report, cancel=cancel)
  except (OSError, ValueError, TimeoutError) as error:
    revision.extraction = "failed"
    revision.diagnostics = str(error)
    raise
  revision.extraction = "passed"
  revision.diagnostics = ""


def check_duckdb_result(session, revision):
  revision.result_check = "running"
  try:
    data, columns = benchmark_data(session)
    report = revision.root / "result-check"
    report.mkdir(exist_ok=True)
    matches, expected, actual = engine.check_projected_results(
      session.query, columns, revision.root, data, report, on_stage=session.step)
  except (ValueError, OSError, TimeoutError) as error:
    revision.result_check = "error"
    session.message("error", f"DuckDB result check could not finish. {error}", verification=True)
  else:
    revision.result_check = "matched" if matches else "mismatch"
    if matches:
      session.message("system", f"✅ Rust and DuckDB match on all {expected:,} sorted projected rows.", verification=True)
    else:
      session.message("error", f"Sorted projected rows differ. DuckDB returned {expected:,} rows and Rust returned "
                      f"{actual:,} rows.", verification=True)


def process(session, action, prompt, *, repair_context=False):
  cancel = session.cancel
  model, effort = session.model, session.effort
  previous_diff = session.diff
  previous_pending = session.pending
  verification = repair_context or action in ("extract", "check-result", "prepare-proof", "prove")

  def record_usage(usage):
    BUDGET.record(uuid4().hex, session.id, action, model, usage)

  try:
    if action in ("baseline", "optimize", "repair", "import-rust"):
      session.step("Preparing the in-memory data and timing DuckDB…")
      data, columns = benchmark_data(session, cancel)
      engine.check_cancelled(cancel)
    if action == "baseline":
      return
    if action == "import-rust":
      revision = create_revision(session, columns)
      revision.source.write_text(prompt, encoding="utf-8")
      revision.time = engine.measure(revision.root, data, revision.root / "logs",
                                     on_stage=session.step, cancel=cancel)
      with session.lock:
        engine.check_cancelled(cancel)
        activate(session, revision)
        session.rust_imported = True
        session.diff = ""
        session.cancel = None
        session.message("system", f"Imported {revision.source.name}. Rust median {revision.time:.3f} ms across five runs.")
      return
    if action in ("optimize", "repair"):
      with session.lock:
        old = session.current
        messages = [m for m in session.messages if repair_context or not m["verification"]]
        history = "\n".join(f"{m['role']}: {m['text'][:1800]}" for m in messages[-8:])
        if action == "repair":
          session.pending = None
      stub, row = rust_scaffold(session.query)
      before = old.source.read_text() if old else stub
      diagnostics = old.diagnostics if repair_context and old else ""
      session.step("Waiting for a reply…")
      BUDGET.check(session.id)
      after, reply = engine.model_turn(session.query, columns, before, history, prompt,
                                       diagnostics, result_row=row, cancel=cancel,
                                       repair_context=repair_context, model=model, effort=effort, on_usage=record_usage)
      if after is None:
        if action == "repair":
          raise ValueError("Foundry did not return a Rust repair. " + reply)
        with session.lock:
          engine.check_cancelled(cancel)
          session.message("assistant", reply, verification=verification)
          session.cancel = None
        return
      engine.check_cancelled(cancel)
      revision = create_revision(session, columns)
      revision.source.write_text(after)
      if action == "repair":
        try:
          check_extraction(session, revision, cancel=cancel)
        except engine.ExtractionToolError:
          diagnostics = revision.diagnostics
          session.step("The first repair failed extraction. Trying one more revision…")
          BUDGET.check(session.id)
          revised, reply = engine.model_turn(
            session.query, columns, after, history,
            engine.read_prompt("revise-repair"), diagnostics,
            result_row=row, repair_context=True, model=model, effort=effort, on_usage=record_usage, cancel=cancel)
          if revised is None or revised in (before, after):
            raise ValueError(f"Foundry did not return a new Rust repair.\n{diagnostics}")
          engine.check_cancelled(cancel)
          after = revised
          revision = create_revision(session, columns)
          revision.source.write_text(after)
          check_extraction(session, revision, cancel=cancel)
      with session.lock:
        engine.check_cancelled(cancel)
        session.diff = engine.source_diff(before, after, revision.source.name)
        if reply:
          session.message("assistant", reply, verification=verification)
      revision.time = engine.measure(revision.root, data, revision.root / "logs",
                                     on_stage=session.step, cancel=cancel)
      if action == "repair":
        with session.lock:
          engine.check_cancelled(cancel)
          session.pending = revision
          session.cancel = None
          session.message("system", f"Proposed repair passed extraction and ran in {revision.time:.3f} ms.",
                          verification=True)
      else:
        with session.lock:
          engine.check_cancelled(cancel)
          activate(session, revision)
          session.cancel = None
          session.message("system", f"Rust median {revision.time:.3f} ms across five runs.")
      return
    revision = session.current
    if action == "extract":
      check_extraction(session, revision)
      session.message("system", "Aeneas extraction and the Lean axiom check passed.", verification=True)
    elif action == "check-result":
      check_duckdb_result(session, session.pending or revision)
    elif action == "prepare-proof":
      workspace = revision.root / "proof-attempts" / uuid4().hex
      workspace.parent.mkdir(exist_ok=True)
      session.step("Staging Spec.lean and Contract.lean…")
      engine.proof_workspace(session.query, revision.root, revision.generated, workspace)
      with session.lock:
        revision.proof_workspace = workspace
      session.step("Checking the specification and proof contract…")
      engine.check_proof_inputs(session.query, workspace,
                                lambda line: session.step(line[:280]) if line else None)
      with session.lock:
        revision.proof_prepared = True
      session.message("system", "Spec.lean and Contract.lean are ready to review. Start proof when ready.",
                      verification=True)
    elif action == "prove":
      BUDGET.check(session.id)
      revision.proof = "running"
      session.step("Checking proof inputs before starting Codex…")
      counterexample = engine.run_proof_launcher(session.query, revision.proof_workspace,
                                                  lambda line: session.step(line[:280]) if line else None, record_usage,
                                                  model=model, effort=effort, rates=BUDGET.rates_for(model))
      with session.lock:
        if counterexample:
          revision.proof = "counterexample"
          session.message("error", f"Lean verified a counterexample to the Q{session.query.number} contract.",
                          verification=True)
          return
        publish_verified_timing(session, revision)
        revision.proof = "verified"
        session.message("system", f"Lean verified the Q{session.query.number} refinement proof.", verification=True)
  except engine.Cancelled:
    pass
  except Exception as error:
    with session.lock:
      if cancel is None or not cancel.is_set():
        if action == "prove" and session.current:
          session.current.proof = "failed"
        if action == "check-result":
          (session.pending or session.current).result_check = "error"
        session.cancel = None
        session.message("error", str(error)[-5000:], verification=verification)
        logging.warning("%s failed for %s (%s)", action, session.id, type(error).__name__)
  finally:
    with session.lock:
      if cancel is not None and cancel.is_set():
        session.diff = previous_diff
        session.pending = previous_pending
        session.message("system", "Stopped.")
      session.cancel = None
      session.busy = None
      session.stage = ""


def activate(session, revision):
  with session.lock:
    if session.current is not None and session.current.extraction == "passed":
      session.previous = session.current.time
    session.current = revision
    session.pending = None


def submit(session, action, prompt=""):
  with session.lock:
    if action == "stop":
      if session.cancel is not None:
        session.cancel.set()
        session.stage = "Stopping…"
      return
    if session.busy:
      raise ValueError("Wait for the current action to finish.")
    if action == "set-model":
      BUDGET.rates_for(prompt)
      session.model = prompt
      efforts = MODEL_EFFORTS[prompt]
      if session.effort not in efforts:
        session.effort = engine.EFFORT if engine.EFFORT in efforts else efforts[0]
      return
    if action == "set-effort":
      if prompt not in MODEL_EFFORTS[session.model]:
        raise ValueError("Choose a supported reasoning effort for this model.")
      session.effort = prompt
      return
    revision = session.current
    if action == "apply":
      if session.pending is None:
        raise ValueError("There is no checked repair to apply.")
      activate(session, session.pending)
      session.message("system", "Repair applied. The timing chart now shows the repaired Rust revision.",
                      verification=True)
      return
    if action in ("extract", "repair", "prepare-proof", "prove") and revision is None:
      raise ValueError("Run a Rust implementation first.")
    if action == "repair" and revision.extraction != "failed":
      raise ValueError("Check the current Rust revision with Aeneas first.")
    if action == "check-result":
      checked = session.pending or revision
      if checked is None or checked.extraction != "passed":
        raise ValueError("Pass the Aeneas extraction check first.")
    if action in ("prepare-proof", "prove") and (
        not session.query.native or revision.extraction != "passed" or not revision.generated):
      raise ValueError("Proof requires a successful extraction and its trusted contract.")
    if action == "prepare-proof" and revision.proof_prepared:
      return
    if action == "prove" and not revision.proof_prepared:
      raise ValueError("Prepare Spec.lean and Contract.lean before starting a proof.")
    if action == "optimize":
      if not prompt.strip() or len(prompt) > 8000:
        raise ValueError("Enter an optimization request of 1–8,000 characters.")
    if action == "import-rust":
      if session.rust_imported:
        raise ValueError("This query session already has an imported Rust file. Start a new session to import another.")
      if not prompt.strip() or "\x00" in prompt or len(prompt.encode("utf-8")) > RUST_UPLOAD_LIMIT:
        raise ValueError("Choose a nonempty UTF-8 Rust file of at most 256 KiB.")
      session.cancel = threading.Event()
    if action in MODEL_ACTIONS:
      BUDGET.check(session.id)
    repair_context = action == "repair"
    if action in ("optimize", "repair"):
      repair_prompt = engine.read_prompt("repair")
      if action == "repair":
        prompt = repair_prompt
      repair_context = prompt.strip() == repair_prompt
      session.cancel = threading.Event()
      session.message("user", prompt, verification=repair_context)
    if action == "extract":
      session.pending = None
    session.busy = action
    session.stage = "Queued…"
    POOL.submit(process, session, action, prompt, repair_context=repair_context)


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
  submit(session, "baseline")
  return session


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
    target = workspace / "lean" / session.query.native_target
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
    correctness_lines = None
    if correctness := files.get("Correctness.lean"):
      try:
        with correctness.open("rb") as source:
          correctness_lines = sum(1 for _ in source)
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
      "busy": session.busy, "stage": session.stage, "diff": session.diff,
      "canStop": session.cancel is not None and not session.cancel.is_set(),
      "extraction": revision.extraction if revision else "unchecked",
      "resultCheck": checked.result_check if checked else "unchecked",
      "resultCheckAvailable": bool(checked and checked.extraction == "passed"),
      "repairReady": session.pending is not None,
      "proof": revision.proof if revision else "unproved", "proofAvailable": session.query.native,
      "proofPrepared": bool(revision and revision.proof_prepared),
      "files": sorted(files), "correctnessLines": correctness_lines,
    }


class Handler(BaseHTTPRequestHandler):
  def log_request(self, code="-", size="-"):
    if (self.command == "GET" and self.path.startswith("/api/sessions/")
        and self.path.count("/") == 3 and code == 200):
      return
    super().log_request(code, size)

  def respond(self, body, status=200, kind="application/json; charset=utf-8"):
    if not isinstance(body, bytes):
      body = json.dumps(body).encode()
    self.send_response(status)
    self.send_header("Content-Type", kind)
    self.send_header("Content-Length", str(len(body)))
    self.send_header("Cache-Control", "no-store")
    self.send_header("X-Content-Type-Options", "nosniff")
    self.send_header("Content-Security-Policy",
                     "default-src 'self'; style-src 'self' 'unsafe-inline'; frame-ancestors 'none'")
    self.end_headers()
    self.wfile.write(body)

  def request_matches_origin(self):
    host = self.headers.get("Host", "")
    if host.split(":", 1)[0] not in ("localhost", "127.0.0.1"):
      return False
    origin = self.headers.get("Origin")
    return not origin or origin == f"http://{host}"

  def dispatch(self, method):
    if not self.request_matches_origin():
      self.respond({"error": "Use the demo through localhost."}, 403)
      return
    url = urlsplit(self.path)
    parts = url.path.strip("/").split("/")
    try:
      if method == "GET" and url.path == "/api/catalog":
        queries = [dict(benchmark=q.benchmark, number=q.number, sql=q.sql)
                   for q in catalog().values()]
        self.respond({"queries": queries, "tpchScale": TPCH_SCALE, "budget": BUDGET.snapshot(),
                      "models": BUDGET.models, "efforts": MODEL_EFFORTS[engine.MODEL],
                      "model": engine.MODEL, "effort": engine.EFFORT})
        return
      if method == "GET" and url.path in STATIC_ASSETS:
        file = STATIC / STATIC_ASSETS[url.path]
        kind = mimetypes.guess_type(file)[0]
        if kind.startswith("text/") or file.suffix == ".js":
          kind += "; charset=utf-8"
        self.respond(file.read_bytes(), kind=kind)
        return
      payload = {}
      rust_upload = method == "POST" and len(parts) == 4 and parts[:2] == ["api", "sessions"] and parts[3] == "rust"
      if method == "POST":
        size = int(self.headers.get("Content-Length", "0"))
        if rust_upload:
          if self.headers.get_content_type() != "text/plain" or not 1 <= size <= RUST_UPLOAD_LIMIT:
            raise ValueError("Choose a UTF-8 Rust file of at most 256 KiB.")
          rust_source = self.rfile.read(size).decode("utf-8")
        else:
          if self.headers.get_content_type() != "application/json" or not 1 <= size <= 32000:
            raise ValueError("Send a JSON request of at most 32 KB.")
          payload = json.loads(self.rfile.read(size))
          if not isinstance(payload, dict):
            raise ValueError("Send a JSON object.")
      if method == "POST" and parts == ["api", "sessions"]:
        session = create_session(str(payload["benchmark"]), int(payload["query"]),
                                 str(payload.get("name", "")))
        self.respond(snapshot(session), 201)
        return
      if parts[:2] == ["api", "sessions"] and len(parts) in (3, 4):
        with LOCK:
          session = SESSIONS.get(parts[2])
        if not session:
          self.respond({"error": "Session expired. Select the query to start a new session."}, 404)
          return
        if method == "GET" and len(parts) == 3:
          self.respond(snapshot(session))
          return
        if method == "GET" and parts[3:] == ["file"]:
          name = parse_qs(url.query).get("name", [""])[0]
          with session.lock:
            file = preview_files(session).get(name)
            if file is None:
              raise ValueError("That file is unavailable.")
            with file.open("rb") as source:
              contents = source.read(300001)
          self.respond({"name": name, "text": contents[:300000].decode(errors="replace"),
                        "truncated": len(contents) > 300000})
          return
        if rust_upload:
          submit(session, "import-rust", rust_source)
          self.respond(snapshot(session), 202)
          return
        if method == "POST" and parts[3:] == ["actions"]:
          action = payload.get("action")
          if action not in ("baseline", "optimize", "extract", "repair", "apply", "check-result", "prepare-proof",
                            "prove", "stop", "set-model", "set-effort"):
            raise ValueError("Unknown action.")
          submit(session, action, str(payload.get("prompt", "")))
          self.respond(snapshot(session), 202)
          return
      self.respond({"error": "Page not found."}, 404)
    except (ValueError, KeyError, FileNotFoundError, TypeError) as error:
      self.respond({"error": str(error)}, 400)
    except Exception:
      logging.exception("Request failed")
      self.respond({"error": "Server request failed. Check the demo logs."}, 500)

  def do_GET(self):
    self.dispatch("GET")

  def do_POST(self):
    self.dispatch("POST")


def main():
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("--port", type=int, default=8765)
  args = parser.parse_args()
  catalog()
  with open_database():
    pass
  with ThreadingHTTPServer(("127.0.0.1", args.port), Handler) as server:
    print(f"Demo listening on http://127.0.0.1:{server.server_port}", flush=True)
    server.serve_forever()


if __name__ == "__main__":
  main()
