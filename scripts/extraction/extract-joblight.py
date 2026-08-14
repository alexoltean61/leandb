#!/usr/bin/env python3
"""Extract JOB-light queries sequentially, with per-query outputs and progress."""

import argparse
import difflib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

# Support direct execution from any working directory.
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.misc.joblight_targets import FOLDERS, IMPL, METHODS, ROOT, compact_entries, full_entries

LEAN = ROOT / "lean"
EXTRACTION_RUNS = ROOT / "results/extraction/joblight"
EXTRACTION_EVIDENCE = ROOT / ".formalising/extraction/joblight"
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def tool_path(value, local, fallback):
  value = value or (str(ROOT / local) if (ROOT / local).is_file() else fallback)
  resolved = shutil.which(value)
  if resolved is None:
    raise ValueError(f"tool not found: {value}")
  return resolved


def save(path, value):
  if "selected_queries" in value:
    value["total_queries"] = len(value["selected_queries"])
    value["completed_queries"] = sum(
      value["queries"].get(str(q), {}).get("status") == "completed"
      and value["queries"].get(str(q), {}).get("source_stamp") == value["source_stamp"]
      for q in value["selected_queries"]
    )
  temporary = path.with_suffix(path.suffix + ".tmp")
  temporary.write_text(json.dumps(value, indent=2) + "\n")
  temporary.replace(path)


def phase(command, cwd, log, label):
  start = time.monotonic()
  print(f"  {label}: started; log {log}", flush=True)
  with log.open("w") as output:
    process = subprocess.Popen(command, cwd=cwd, stdout=output, stderr=subprocess.STDOUT)
    try:
      while True:
        try:
          status = process.wait(timeout=15)
          break
        except subprocess.TimeoutExpired:
          print(f"  {label}: running ({time.monotonic() - start:.0f}s)", flush=True)
    except BaseException:
      process.terminate()
      process.wait()
      raise
  seconds = time.monotonic() - start
  if status:
    print("\n".join(log.read_text().splitlines()[-30:]), flush=True)
    raise RuntimeError(f"{label} failed with exit {status}; see {log}")
  print(f"  {label}: done ({seconds:.1f}s)", flush=True)
  return seconds


def namespace_for(implementation, query):
  if implementation == "nested-loop" and query == 1:
    return "joblight"
  if implementation == "optimized":
    return f"joblight_optimized_full_q{query}"
  return f"joblight_{implementation.replace('-', '_')}_q{query}"


def charon_command(charon, symbol, llbc):
  return [charon, "cargo", "--preset=aeneas", "--start-from", symbol,
      "--dest-file", str(llbc), "--", "--lib"]


def aeneas_command(aeneas, namespace, llbc, dest):
  return [aeneas, "-backend", "lean", "-no-progress-bar", "-abort-on-error",
      "-diagnose-translation", "-namespace", namespace, str(llbc), "-dest", str(dest)]


def generated_filename(llbc):
  return llbc.stem[0].upper() + llbc.stem[1:] + ".lean"


def query_module(query):
  return f"Q{query}.FullRow"


def extract_for_audit(charon, aeneas, root, llbc, symbol, namespace, query):
  dest = llbc.parent
  path = dest / "timings.json"
  timings = {
    "charon": phase(charon_command(charon, symbol, llbc), root, dest / "charon.log", f"Q{query} Charon"),
  }
  save(path, timings)
  timings["aeneas"] = phase(aeneas_command(aeneas, namespace, llbc, dest), root,
    dest / "aeneas.log", f"Q{query} Aeneas")
  save(path, timings)


def extract_compact(implementation, query, target, charon, aeneas, dest):
  module = implementation.replace("-", "_")
  namespace = (f"joblight_optimized_compact_q{query}" if implementation == "optimized"
               else f"joblight_compact_{module}_q{query}")
  symbol = f"{target.crate}::{module}::{target.module}::{target.function}"
  llbc = dest / f"joblight-compact-{implementation}-q{query}.llbc"
  extract_for_audit(charon, aeneas, target.root, llbc, symbol, namespace, query)
  lean_module = target.module.replace("::", ".")
  return llbc, dest / generated_filename(llbc), f"{namespace}.{module}.{lean_module}.{target.function}"


def audit_generated(lean, entry, log, module=None):
  source = lean.read_text()
  if re.search(r"(?m)^\s*(?:axiom|opaque)\b|\b(?:sorry|admit)\b", source):
    raise RuntimeError(f"extraction contains an opaque stand-in or proof placeholder: {lean}")
  audit = lean.with_name("Audit.lean")
  audit.write_text((f"import {module}\n" if module else source) + f"\n#print axioms {entry}\n")
  phase(["lake", "env", "lean", str(audit)], LEAN, log, "Lean axiom audit")
  report = log.read_text()
  match = re.search(rf"(?m)^'{re.escape(entry)}' depends on axioms: \[([^\]]*)\]$", report)
  if match:
    axioms = {axiom.strip() for axiom in match[1].split(",") if axiom.strip()}
  elif f"'{entry}' does not depend on any axioms" in report:
    axioms = set()
  else:
    raise RuntimeError(f"no axiom report for {entry}; see {log}")
  if axioms - ALLOWED_AXIOMS:
    raise RuntimeError(f"unexpected axioms for {entry}: {', '.join(sorted(axioms - ALLOWED_AXIOMS))}")
  log.with_suffix(".json").write_text(json.dumps({entry: sorted(axioms)}, indent=2) + "\n")
  return axioms


def check_generated(implementation, queries, entries, charon, aeneas, directory, compact=False):
  lean_dir = LEAN.joinpath("VerifiedBespoke", "Joblight", *METHODS[implementation].split("."))
  for query in queries:
    dest = directory / f"q{query}"
    dest.mkdir(parents=True, exist_ok=False)
    relative = f"Q{query}.CompactRow" if compact else query_module(query)
    expected = lean_dir.joinpath(*relative.split(".")) / "Generated.lean"
    if not expected.is_file():
      raise RuntimeError(f"Missing extraction {expected.relative_to(ROOT)}")
    if compact:
      _, fresh, entry = extract_compact(implementation, query, entries[query], charon, aeneas, dest)
    else:
      llbc = dest / f"joblight-{implementation}-q{query}.llbc"
      module = implementation.replace("-", "_")
      symbol = f"joblight::{module}::{entries[query]}::q{query}"
      namespace = namespace_for(implementation, query)
      entry = f"{namespace}.{module}.{entries[query].replace('::', '.')}.q{query}"
      extract_for_audit(charon, aeneas, ROOT, llbc, symbol, namespace, query)
      fresh = dest / generated_filename(llbc)
    if expected.read_bytes() != fresh.read_bytes():
      diff_path = dest / "Generated.diff"
      diff_path.write_text("".join(difflib.unified_diff(
        expected.read_text().splitlines(keepends=True), fresh.read_text().splitlines(keepends=True),
        fromfile=str(expected), tofile=str(fresh),
      )))
      raise RuntimeError(f"Stored extraction differs from fresh extraction: {expected}. See {diff_path}")
    print(f"  Q{query}: fresh extraction matches {expected.relative_to(ROOT)}", flush=True)
    audit_generated(fresh, entry, dest / "axioms.log")


def install_compact(implementation, query, target, folder, charon, aeneas):
  relative = Path(implementation) / "compact" / f"q{query}"
  logs = EXTRACTION_RUNS / relative
  logs.mkdir(parents=True, exist_ok=True)
  with tempfile.TemporaryDirectory(prefix=f"compact-q{query}-", dir=logs) as temporary:
    work = Path(temporary)
    try:
      llbc, lean, entry = extract_compact(implementation, query, target, charon, aeneas, work)
      audit_generated(lean, entry, logs / "candidate-axioms.log")
      lean_root = LEAN.joinpath("VerifiedBespoke", "Joblight", *METHODS[implementation].split("."))
      lean_target = lean_root / f"Q{query}/CompactRow/Generated.lean"
      llbc_target = ROOT / "src/joblight/llbc" / folder.relative_to(IMPL) / "compact-row" / llbc.name
      for original, target in ((llbc, llbc_target), (lean, lean_target)):
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, target)
      module = f"VerifiedBespoke.Joblight.{METHODS[implementation]}.Q{query}.CompactRow.Generated"
      phase(["nice", "-n", "19", "lake", "build", module], LEAN,
        logs / "lean-build.log", f"Q{query} generated module")
      axioms = audit_generated(lean, entry, logs / "axioms.log", module)
      evidence = EXTRACTION_EVIDENCE / relative / "axioms.json"
      evidence.parent.mkdir(parents=True, exist_ok=True)
      save(evidence, axioms)
      if implementation == "optimized":
        write_optimized_index()
      print(f"  Installed {lean_target.relative_to(ROOT)}", flush=True)
    finally:
      for name in ("charon.log", "aeneas.log", "timings.json"):
        if (work / name).is_file():
          shutil.copyfile(work / name, logs / name)


def main():
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("implementation", help="implementation selector or Rust source folder")
  parser.add_argument("--queries", default="all", help="all or comma-separated query numbers")
  parser.add_argument("--charon", default=os.environ.get("CHARON"))
  parser.add_argument("--aeneas", default=os.environ.get("AENEAS"))
  mode = parser.add_mutually_exclusive_group()
  mode.add_argument("--check-generated", type=Path, metavar="OUTPUT_DIR",
            help="re-extract into OUTPUT_DIR and require an exact match to the stored Lean")
  mode.add_argument("--if-missing", action="store_true",
            help="install only queries without a Generated.lean file")
  parser.add_argument("--input-layout", choices=("FullRow", "CompactRow"),
          help="select the input layout for extraction (default: CompactRow for optimized, FullRow otherwise)")
  parser.add_argument("--compact-q46", action="store_true", help="extract the compact Q46 entry point")
  args = parser.parse_args()
  implementation = args.implementation
  if implementation not in FOLDERS:
    requested = Path(implementation).resolve()
    implementation = next((name for name, path in FOLDERS.items() if path == requested), None)
    if implementation is None:
      parser.error(f"expected a Rust implementation folder or one of: {', '.join(FOLDERS)}")
  folder = FOLDERS[implementation]
  layout = args.input_layout or ("CompactRow" if implementation == "optimized" else "FullRow")
  compact = args.compact_q46 or layout == "CompactRow"
  if compact:
    entries = compact_entries(implementation)
  else:
    entries = full_entries(implementation)
    if not entries:
      parser.error(f"no FullRow entry points found for {implementation}")
  available = set(entries)
  try:
    queries = sorted(available) if args.queries == "all" else sorted({int(q) for q in args.queries.split(",")})
  except ValueError:
    parser.error("queries must be all or comma-separated integers")
  if not queries or not set(queries) <= available:
    supported = ",".join(str(q) for q in sorted(available))
    layout = "CompactRow" if compact else "FullRow"
    parser.error(f"{implementation} {layout} supports: {supported or 'no queries'}")
  if args.compact_q46 and (args.input_layout == "FullRow" or queries != [46]):
    parser.error("--compact-q46 requires --queries 46 and CompactRow")

  if args.check_generated is not None:
    return run_extraction(args, implementation, folder, compact, entries, queries)
  lock_path = LEAN / ".lake" / f"joblight-extract-{implementation}.lock"
  lock_path.parent.mkdir(parents=True, exist_ok=True)
  with lock_path.open("a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    return run_extraction(args, implementation, folder, compact, entries, queries)


def run_extraction(args, implementation, folder, compact, entries, queries):
  if args.if_missing:
    layout = "CompactRow" if compact else "FullRow"
    lean_dir = LEAN / "VerifiedBespoke" / "Joblight" / METHODS[implementation]
    missing = []
    for query in queries:
      generated = lean_dir / f"Q{query}" / layout / "Generated.lean"
      if generated.exists() or generated.is_symlink():
        print(f"  Q{query}: keeping existing {generated.relative_to(ROOT)}", flush=True)
      else:
        missing.append(query)
    queries = missing
    if not queries:
      return 0

  charon = tool_path(args.charon, "aeneas/charon/bin/charon", "charon")
  aeneas = tool_path(args.aeneas, "aeneas/bin/aeneas", "aeneas")
  os.environ.setdefault("LEAN_NUM_THREADS", "4")
  if args.check_generated is not None:
    try:
      check_generated(implementation, queries, entries, charon, aeneas,
        args.check_generated.resolve(), compact)
    except (OSError, RuntimeError) as error:
      print(str(error), flush=True)
      return 1
    return 0
  if compact:
    try:
      for query in queries:
        install_compact(implementation, query, entries[query], folder, charon, aeneas)
    except (OSError, RuntimeError) as error:
      print(str(error), flush=True)
      return 1
    return 0
  rust_module = implementation.replace("-", "_")
  method = METHODS[implementation]
  llbc_dir = ROOT / "src/joblight/llbc" / folder.relative_to(IMPL)
  lean_module = f"VerifiedBespoke.Joblight.{method}"
  lean_dir = LEAN.joinpath(*lean_module.split("."))
  logs = EXTRACTION_RUNS / implementation
  for directory in (llbc_dir, lean_dir, logs):
    directory.mkdir(parents=True, exist_ok=True)
  progress_path = logs / "progress.json"
  progress = json.loads(progress_path.read_text()) if progress_path.exists() else {"queries": {}}

  digest = hashlib.sha256()
  sources = [*IMPL.glob("*.rs"),
       ROOT / "Cargo.toml", ROOT / "Cargo.lock", Path(__file__), ROOT / "Makefile"]
  sources.extend(folder.glob("*.rs"))
  sources.extend((folder / "compact").glob("*.rs"))
  sources.extend((folder / "full").glob("*.rs"))
  sources.extend((folder / "shared").glob("*.rs"))
  for source in sorted(sources):
    digest.update(str(source.relative_to(ROOT)).encode())
    digest.update(source.read_bytes())
  for binary in (charon, aeneas):
    digest.update(f"{binary}:{Path(binary).stat().st_mtime_ns}".encode())
  stamp = digest.hexdigest()
  progress.update(implementation=implementation, selected_queries=queries,
          source_stamp=stamp, status="preflight", current_query=None)
  progress.pop("error", None)
  save(progress_path, progress)
  try:
    phase(["nice", "-n", "19", "lake", "exe", "cache", "get"], LEAN,
       logs / "cache.log", "Lean cache")
    for index, query in enumerate(queries, 1):
      print(f"[{index}/{len(queries)}] {implementation} Q{query}", flush=True)
      relative = query_module(query)
      llbc_parent = llbc_dir / "full-row"
      llbc_parent.mkdir(parents=True, exist_ok=True)
      llbc = llbc_parent / f"joblight-{implementation}-q{query}.llbc"
      lean = lean_dir.joinpath(*relative.split(".")) / "Generated.lean"
      previous = progress["queries"].get(str(query), {})
      if previous.get("status") == "completed" and previous.get("source_stamp") == stamp and llbc.exists() and lean.exists():
        print("  cached: extraction and Lean check already completed", flush=True)
        continue
      record = {"status": "running", "source_stamp": stamp,
           "llbc": str(llbc.relative_to(ROOT)), "lean": str(lean.relative_to(ROOT)),
           "phase": "charon", "seconds": {}}
      progress["queries"][str(query)] = record
      progress.update(status="running", current_query=query)
      save(progress_path, progress)
      symbol = f"joblight::{rust_module}::{entries[query]}::q{query}"
      record["seconds"]["charon"] = phase(
        charon_command(charon, symbol, llbc), ROOT,
        logs / f"q{query}-charon.log", f"Q{query} Charon")
      record["phase"] = "aeneas"
      save(progress_path, progress)
      # Every query retains concrete types/helpers in its own namespace.
      # Nested-loop Q1 keeps the namespace used by its existing proof.
      namespace = namespace_for(implementation, query)
      lean.parent.mkdir(parents=True, exist_ok=True)
      with tempfile.TemporaryDirectory(prefix="joblight-extract-") as temporary:
        record["seconds"]["aeneas"] = phase(
          aeneas_command(aeneas, namespace, llbc, temporary), ROOT,
          logs / f"q{query}-aeneas.log", f"Q{query} Aeneas")
        filename = generated_filename(llbc)
        fresh = Path(temporary) / filename
        entry = f"{namespace}.{rust_module}.{entries[query].replace('::', '.')}.q{query}"
        audit_generated(fresh, entry, logs / f"q{query}-candidate-axioms.log")
        shutil.copyfile(fresh, lean)
        record["phase"] = "lean"
        save(progress_path, progress)
        module = f"{lean_module}.{relative}.Generated"
        record["seconds"]["lean"] = phase(
          ["nice", "-n", "19", "lake", "build", module],
          LEAN, logs / f"q{query}-lean.log", f"Q{query} Lean")
        axioms = audit_generated(fresh, entry, logs / f"q{query}-axioms.log", module)
        evidence = EXTRACTION_EVIDENCE / implementation / f"q{query}-axioms.json"
        evidence.parent.mkdir(parents=True, exist_ok=True)
        save(evidence, axioms)
      record.update(status="completed", phase="completed", namespace=namespace)
      save(progress_path, progress)
      write_index(lean_dir, lean_module, progress, stamp)
    write_index(lean_dir, lean_module, progress, stamp)
    progress.update(status="completed", current_query=None)
    save(progress_path, progress)
    print(f"Completed {len(queries)} selected queries; progress: {progress_path.relative_to(ROOT)}", flush=True)
    return 0
  except (Exception, KeyboardInterrupt) as error:
    query = progress.get("current_query")
    if query is not None:
      progress["queries"][str(query)]["status"] = "failed"
    progress.update(status="failed", error=str(error))
    save(progress_path, progress)
    if implementation == "optimized":
      write_optimized_index()
    print(f"Extraction stopped at Q{query}: {error}", flush=True)
    return 130 if isinstance(error, KeyboardInterrupt) else 1


def write_index(lean_dir, lean_module, progress, stamp):
  if progress["implementation"] == "optimized":
    write_optimized_index()
    return
  completed = sorted(int(q) for q, record in progress["queries"].items()
           if record.get("status") == "completed" and record.get("source_stamp") == stamp)
  path = lean_dir.with_suffix(".lean")
  if path.exists() and not path.read_text().startswith("-- Generated import index"):
    archive = EXTRACTION_RUNS / progress["implementation"] / f"previous-{path.name}"
    if not archive.exists():
      shutil.copyfile(path, archive)
  text = "-- Generated import index of successfully extracted and checked queries.\n"
  text += "-- Each query has its own namespace; see the extraction progress.json.\n"
  text += "".join(
    f"import {lean_module}.{query_module(q)}.Generated\n" for q in completed
  )
  path.write_text(text)


def write_optimized_index():
  """Import the active optimized extractions, preferring compact inputs."""
  benchmark = LEAN / "VerifiedBespoke" / "Joblight"
  progress = EXTRACTION_RUNS / "optimized/progress.json"
  lock_path = LEAN / ".lake" / "optimized-index.lock"
  lock_path.parent.mkdir(parents=True, exist_ok=True)
  with lock_path.open("a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    full_records = json.loads(progress.read_text())["queries"] if progress.is_file() else {}
    modules = {}
    for layout in ("FullRow", "CompactRow"):
      for generated in (benchmark / "Optimized").glob(f"Q*/{layout}/Generated.lean"):
        number = generated.parents[1].name.removeprefix("Q")
        if not number.isdigit():
          continue
        if layout == "FullRow":
          record = full_records.get(number)
          evidence = EXTRACTION_EVIDENCE / "optimized" / f"q{number}-axioms.json"
          if record is None and not evidence.is_file():
            continue
          if record is not None and record.get("status") != "completed":
            continue
        modules[int(number)] = f"VerifiedBespoke.Joblight.Optimized.Q{number}.{layout}.Generated"
    text = "-- Generated import index of the active optimized extractions.\n"
    text += "".join(f"import {modules[query]}\n" for query in sorted(modules))
    with tempfile.TemporaryDirectory(dir=benchmark) as temporary:
      index = Path(temporary) / "Optimized.lean"
      index.write_text(text)
      index.replace(benchmark / index.name)


if __name__ == "__main__":
  raise SystemExit(main())
