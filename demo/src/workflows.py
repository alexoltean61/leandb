"""Queue session actions and run the benchmark and verification workflows."""
from concurrent.futures import ThreadPoolExecutor
import json
import logging
import shutil
import threading
from uuid import uuid4

from . import engine, sessions
from .bench import prepare, rust_metrics, rust_scaffold, setup_crate

MODEL_ACTIONS = {"optimize", "repair", "prove"}
RUST_UPLOAD_LIMIT = 256 * 1024
POOL = ThreadPoolExecutor(max_workers=3)


def benchmark_data(session, cancel=None):
  cache = sessions.STATE / "datasets" / session.data_id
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
  return sessions.Revision(root, source)


def measure_candidate(session, revision, data, cancel, *, remember_failure=True):
  try:
    return engine.measure(revision.root, data, revision.root / "logs", on_stage=session.step, cancel=cancel)
  except (OSError, ValueError, TimeoutError) as error:
    with session.lock:
      if remember_failure and (cancel is None or not cancel.is_set()):
        session.failed_benchmark = revision, str(error)[:5000]
    raise


def check_extraction(session, revision, *, cancel=None):
  engine.check_cancelled(cancel)
  session.step("Running Charon and Aeneas, then checking the generated Lean…")
  with session.lock:
    if revision.proof != "verified":
      revision.proof_workspace = None
      revision.proof_prepared = False
    revision.result_check = "unchecked"
  if session.query.benchmark == "joblight":
    report = (session.root / "results/extraction/joblight/demo"
              / f"q{session.query.number}" / revision.root.name)
  else:
    report = revision.root / "extraction-report"
  report.mkdir(parents=True, exist_ok=True)
  output = revision.root / "lean"
  shutil.rmtree(output, ignore_errors=True)
  revision.generated = None
  try:
    revision.generated = engine.extract(revision.root, output, report, cancel=cancel)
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
  previous_pending = session.pending
  attempted_repair = None
  verification = repair_context or action in ("extract", "check-result", "prepare-proof", "prove")

  def record_usage(usage):
    sessions.BUDGET.record(uuid4().hex, session.id, action, model, usage)

  def proof_progress(line):
    line = line.strip()[:280]
    if any(character.isalnum() for character in line):
      session.step(line)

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
      if old := session.current:
        revision.diff = engine.source_diff(old.source.read_text(), revision.source.read_text(), revision.source.name)
      revision.time = measure_candidate(session, revision, data, cancel)
      with session.lock:
        engine.check_cancelled(cancel)
        sessions.activate(session, revision)
        session.rust_imported = True
        session.cancel = None
        session.message("system", f"Imported {revision.source.name}. Rust median {revision.time:.3f} ms across five runs.")
      return
    if action in ("optimize", "repair"):
      with session.lock:
        old = session.current
        failed_benchmark = session.failed_benchmark if not repair_context else None
        messages = [m for m in session.messages if repair_context or not m["verification"]]
        history = "\n".join(f"{m['role']}: {m['text'][:1800]}" for m in messages[-8:])
        if action == "repair":
          session.pending = None
        verification_status = {
          name: {
            "extraction": revision.extraction,
            "proof_inputs_prepared": revision.proof_prepared,
            "lean_proof": revision.proof,
            "duckdb_result": revision.result_check,
          }
          for name, revision in (("active_rust", old), ("proposed_repair", session.pending))
          if revision is not None
        }
      before = old.source.read_text() if old else rust_scaffold(session.query)
      benchmark_metrics = {"duckdb_median_ms": session.baseline, "previous_rust_median_ms": session.previous}
      if old:
        benchmark_metrics["active_rust"] = {**rust_metrics(old.root / "logs/rust-run.log"), "median_ms": old.time}
      if failed_benchmark:
        failed_revision, error = failed_benchmark
        failed_benchmark = failed_revision.source.read_text(), error
        benchmark_metrics["failed_rust"] = rust_metrics(failed_revision.root / "logs/rust-run.log")
      diagnostics = old.diagnostics if repair_context and old else ""
      session.step("Waiting for a reply…")
      sessions.BUDGET.check(session.id)
      after, reply = engine.model_turn(session.query, columns, before, history, prompt,
                                       diagnostics, cancel=cancel,
                                       repair_context=repair_context, benchmark_failure=failed_benchmark,
                                       benchmark_metrics=benchmark_metrics, verification_status=verification_status,
                                       model=model, effort=effort, on_usage=record_usage)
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
        attempted_repair = (before, after, revision.source.name)
        try:
          check_extraction(session, revision, cancel=cancel)
        except engine.ExtractionError:
          diagnostics = revision.diagnostics
          session.step("The first repair failed extraction. Trying one more revision…")
          sessions.BUDGET.check(session.id)
          revised, reply = engine.model_turn(
            session.query, columns, after, history,
            engine.read_prompt("revise-repair"), diagnostics,
            repair_context=True, benchmark_metrics=benchmark_metrics,
            model=model, effort=effort, on_usage=record_usage, cancel=cancel)
          if revised is None or revised in (before, after):
            raise ValueError(f"Foundry did not return a new Rust repair.\n{diagnostics}")
          engine.check_cancelled(cancel)
          after = revised
          revision = create_revision(session, columns)
          revision.source.write_text(after)
          attempted_repair = (before, after, revision.source.name)
          check_extraction(session, revision, cancel=cancel)
      if old is not None:
        revision.diff = engine.source_diff(before, after, revision.source.name)
      with session.lock:
        engine.check_cancelled(cancel)
        if reply:
          session.message("assistant", reply, verification=verification)
      revision.time = measure_candidate(session, revision, data, cancel, remember_failure=action != "repair")
      if action == "repair":
        with session.lock:
          engine.check_cancelled(cancel)
          session.pending = revision
          session.failed_repair_diff = ""
          session.cancel = None
          session.message("system", f"Proposed repair passed extraction and ran in {revision.time:.3f} ms.",
                          verification=True)
      else:
        with session.lock:
          engine.check_cancelled(cancel)
          sessions.activate(session, revision)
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
      engine.check_proof_inputs(session.query, workspace, proof_progress)
      with session.lock:
        revision.proof_prepared = True
      session.message("system", "Spec.lean and Contract.lean are ready to review. Start proof when ready.",
                      verification=True)
    elif action == "prove":
      sessions.BUDGET.check(session.id)
      revision.proof = "running"
      session.step("Checking proof inputs before starting Codex…")
      counterexample = engine.run_proof_launcher(
        session.query, revision.proof_workspace, proof_progress, record_usage,
        model=model, effort=effort, rates=sessions.BUDGET.rates_for(model))
      with session.lock:
        if counterexample:
          revision.proof = "counterexample"
          session.message("error", f"Lean verified a counterexample to the Q{session.query.number} contract.",
                          verification=True)
          return
        sessions.publish_verified_timing(session, revision)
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
        if attempted_repair is not None:
          session.failed_repair_diff = engine.source_diff(*attempted_repair)
        session.cancel = None
        session.message("error", str(error)[-5000:], verification=verification)
        logging.warning("%s failed for %s (%s)", action, session.id, type(error).__name__)
  finally:
    with session.lock:
      if cancel is not None and cancel.is_set():
        session.pending = previous_pending
        session.message("system", "Stopped.")
      session.cancel = None
      session.busy = None
      session.stage = ""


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
      sessions.BUDGET.rates_for(prompt)
      session.model = prompt
      efforts = sessions.MODEL_EFFORTS[prompt]
      if session.effort not in efforts:
        session.effort = engine.EFFORT if engine.EFFORT in efforts else efforts[0]
      return
    if action == "set-effort":
      if prompt not in sessions.MODEL_EFFORTS[session.model]:
        raise ValueError("Choose a supported reasoning effort for this model.")
      session.effort = prompt
      return
    revision = session.current
    if action == "apply":
      if session.pending is None:
        raise ValueError("There is no checked repair to apply.")
      sessions.activate(session, session.pending)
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
        session.query.benchmark != "joblight" or revision.extraction != "passed" or not revision.generated):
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
      sessions.BUDGET.check(session.id)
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
