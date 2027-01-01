"""Run model turns, sandboxed native builds, extraction, and isolated proofs."""
from contextlib import contextmanager
import difflib
from importlib import import_module
from io import StringIO
from itertools import islice
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request

from .bench import DEMO, ROOT, compact_schema, compact_types, joblight_columns, table_columns
from .budget import load_settings, responses_usage

DEFAULT_ENDPOINT = "https://data-systems-codex.services.ai.azure.com/openai/v1"
SETTINGS = load_settings(DEMO / "budget.toml")
MODEL = SETTINGS["model"]["name"]
EFFORTS = ("low", "medium", "high", "xhigh", "max", "ultra", "persistent")
EFFORT = SETTINGS["model"].get("effort", "medium")
if EFFORT not in EFFORTS:
  raise ValueError(f"Unknown default reasoning effort in demo/budget.toml: {EFFORT}")
LEAN = ROOT / "lean"
TOOLS = LEAN / ".lake/packages/aeneas"
CHARON = Path(os.environ.get("CHARON", TOOLS / "charon/bin/charon")).resolve()
AENEAS = Path(os.environ.get("AENEAS", TOOLS / "bin/aeneas")).resolve()
MIRI_SYSROOT = Path(os.environ.get("MIRI_SYSROOT", Path.home() / ".cache/miri")).resolve()
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
PLACEHOLDERS = re.compile(
  r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe)[ \t]+)*(?:axiom|opaque)\b[^\n]*"
  r"|\b(?:sorry|admit)\b")
ANSI_SGR = re.compile(r"\x1b\[[0-9;]*m")
EXTRACTION_ERROR = re.compile(r"(?mi)^\s*(?:\[error\s*\]|error(?:\[[^\]\n]+\])?:)")
AENEAS_LOCATION = re.compile(r"^Compiler source: ([\w./-]+\.ml), line (\d+)", re.M)
CHARON_LOCATION = re.compile(r"\bcharon/src/([\w./-]+\.rs):(\d+):\d+")
KEY_FILE = Path(os.environ.get("CODEX_HOME", Path.home() / ".codex")) / "foundry-api-key"
BUILD_LOCK = threading.Lock()
RUST_QUEUE_TIMEOUT = 30
RUST_BUILD_TIMEOUT = 60
RUST_RUN_TIMEOUT = 30
RUST_SETUP_CLEANUP_TIMEOUT = 120
RESULT_CHECK_FILE_LIMIT_MIB = 8192


def supported_efforts(model):
  efforts = SETTINGS["model"].get("supported_efforts", {}).get(model, EFFORTS[:4])
  if not isinstance(efforts, (list, tuple)) or not efforts or any(level not in EFFORTS for level in efforts):
    raise ValueError(f"Invalid reasoning efforts for {model} in demo/budget.toml.")
  return tuple(level for level in EFFORTS if level in efforts)


def key():
  value = os.environ.get("FOUNDRY_API_KEY") or (KEY_FILE.read_text() if KEY_FILE.is_file() else "")
  if not value.strip():
    raise ValueError("Set FOUNDRY_API_KEY or put your key in ~/.codex/foundry-api-key on the server.")
  return value.strip()


def endpoint():
  return os.environ.get("DEMO_FOUNDRY_URL", DEFAULT_ENDPOINT).rstrip("/")


def read_prompt(name):
  return (DEMO / "prompts" / f"{name}.md").read_text(encoding="utf-8").strip()


class Cancelled(Exception):
  pass


class ExtractionError(ValueError):
  """An extraction diagnostic the agent can address by revising the Rust."""


def check_cancelled(cancel):
  if cancel is not None and cancel.is_set():
    raise Cancelled


@contextmanager
def build_slot(cancel=None, *, timeout=None):
  deadline = None if timeout is None else time.monotonic() + timeout
  while not BUILD_LOCK.acquire(timeout=.15):
    check_cancelled(cancel)
    if deadline is not None and time.monotonic() >= deadline:
      raise TimeoutError(f"Waiting for the Rust benchmark slot timed out after {timeout}s. Try again.")
  try:
    check_cancelled(cancel)
    yield
  finally:
    BUILD_LOCK.release()


def foundry_request(body):
  secret = key()
  if not endpoint().startswith("https://"):
    raise ValueError("The Foundry endpoint must use HTTPS.")
  req = urllib.request.Request(endpoint() + "/responses", data=body, headers={
    "Content-Type": "application/json", "Authorization": f"Bearer {secret}",
  })
  try:
    with urllib.request.urlopen(req, timeout=360) as response:
      result = json.loads(response.read())
  except urllib.error.HTTPError as error:
    detail = error.read(1000).decode(errors="replace").replace(secret, "[redacted]")
    raise ValueError(f"Foundry returned HTTP {error.code}. {detail}") from error
  response = {"usage": responses_usage(result.get("usage"))}
  if result.get("status") != "completed":
    response["error"] = f"Foundry response did not complete ({result.get('status', 'unknown')})."
  else:
    response["answer"] = "\n".join(content["text"] for item in result.get("output", [])
                                  if item.get("type") == "message" for content in item.get("content", [])
                                  if content.get("type") == "output_text").replace(secret, "[redacted]")
  return response


def cancellable_foundry_request(body, cancel):
  check_cancelled(cancel)
  with subprocess.Popen([sys.executable, "-m", "demo.src.engine", "--foundry-request"], cwd=ROOT,
                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as child:
    try:
      while True:
        check_cancelled(cancel)
        try:
          output, _ = child.communicate(input=body, timeout=.15)
          break
        except subprocess.TimeoutExpired:
          body = None
    finally:
      if child.poll() is None:
        child.kill()
    if child.returncode:
      raise ValueError("The Foundry request worker exited unexpectedly.")
  return json.loads(output)


def model_turn(query, columns, source, history, request, diagnostics="", *,
               repair_context=False, benchmark_failure=None, benchmark_metrics=None,
               verification_status=None, model=MODEL, effort=EFFORT, on_usage=None, cancel=None):
  replacement_header = "Replace the Rust file."
  if query.benchmark == "joblight":
    abi = read_prompt("compact").format(schema=compact_types(*compact_schema(query, columns)))
  else:
    schema = "\n".join(f"db.{table}: " + ", ".join(f"{n} {t}" for n, t in fields)
                       for table, fields in columns.items())
    abi = read_prompt("tpch").format(schema=schema)
  common = read_prompt("instructions").format(replacement_header=replacement_header)
  instructions = f"{common}\n\n{abi}"
  benchmark = "JOBlight" if query.benchmark == "joblight" else "TPC-H"
  context = (f"Selected query: {benchmark} Q{query.number}\n\nSQL:\n{query.sql}"
             f"\n\nCurrent source:\n{source}\n\nRecent chat:\n{history}")
  if benchmark_metrics:
    context += f"\n\nRecorded benchmark metrics (null means unavailable):\n{json.dumps(benchmark_metrics, indent=2)}"
  if verification_status:
    context += f"\n\nRecorded verification status by Rust revision\n{json.dumps(verification_status, indent=2)}"
  if benchmark_failure:
    failed_source, error = benchmark_failure
    context += (f"\n\nMost recent Rust candidate that failed to benchmark:\n{failed_source}"
                f"\n\nBenchmark failure for that candidate:\n{error}")
  if repair_context:
    instructions += f"\n\n{read_prompt('extraction-repair')}"
    if diagnostics:
      context += f"\n\nCurrent Rust revision extraction diagnostics:\n{diagnostics[:11000]}"
      if extractor_source := extractor_source_context(diagnostics):
        context += f"\n\nRead-only extractor source referenced by these diagnostics:\n{extractor_source}"
  context += f"\n\nCurrent request:\n{request}"
  body = json.dumps({"model": model, "instructions": instructions, "input": context,
                     "reasoning": {"effort": effort},
                     "store": False, "max_output_tokens": 18000}).encode()
  response = foundry_request(body) if cancel is None else cancellable_foundry_request(body, cancel)
  if on_usage:
    on_usage(response.get("usage"))
  check_cancelled(cancel)
  if "error" in response:
    raise ValueError(response["error"])
  answer = response["answer"].strip()
  if not answer:
    raise ValueError("Foundry returned an empty reply.")
  first_line, _, replacement = answer.partition("\n")
  if first_line.rstrip() != replacement_header:
    return None, answer
  blocks = list(re.finditer(r"```(?:rust|rs)[ \t]*\n(.*?)\n```", replacement, re.S | re.I))
  if len(blocks) != 1:
    raise ValueError("Foundry did not return one complete Rust file. " + answer[-1200:])
  block = blocks[0]
  return block[1] + "\n", (replacement[:block.start()] + replacement[block.end():]).strip()


def source_diff(before, after, name):
  lines = difflib.unified_diff(StringIO(before).readlines(), StringIO(after).readlines(),
                               f"a/{name}", f"b/{name}")
  return "".join(line if line.endswith("\n") else line + "\n\\ No newline at end of file\n" for line in lines)


def sandbox(work, argv, *, readonly=False, data=None, extra=(), charon=False, cwd=None, output=None,
            benchmark_progress=False):
  args = ["bwrap", "--die-with-parent", "--unshare-all", "--clearenv",
          "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
          "--setenv", "HOME", "/tmp", "--setenv", "CARGO_HOME", "/tmp/cargo",
          "--setenv", "LANG", "C.UTF-8", "--setenv", "LEAN_NUM_THREADS", "2"]
  cargo_bin = Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo") / "bin"
  cargo = shutil.which("cargo") or shutil.which("cargo", path=str(cargo_bin))
  if cargo is None and (charon or argv[0] == "cargo"):
    raise ValueError("Cargo was not found. Install the repository toolchain or add Cargo to PATH.")
  cargo_dir = Path(cargo).absolute().parent if cargo else cargo_bin.absolute()
  rustup_dir = Path(os.environ.get("RUSTUP_HOME", Path.home() / ".rustup")).absolute()
  args += ["--setenv", "RUSTUP_HOME", str(rustup_dir),
           "--setenv", "PATH", f"{cargo_dir}:/usr/bin:/bin",
           "--setenv", "CARGO_NET_OFFLINE", "true"]
  if benchmark_progress:
    args += ["--setenv", "LEANDB_BENCH_PROGRESS", "1"]
  if charon and (MIRI_SYSROOT / "lib/rustlib").is_dir():
    args += ["--setenv", "MIRI_SYSROOT", str(MIRI_SYSROOT)]
    extra = (*extra, MIRI_SYSROOT)
  # Mount only toolchains and the files that this phase needs.
  for path in map(Path, ("/usr", "/bin", "/lib", "/lib64", "/etc/ld.so.cache", "/etc/alternatives",
                         cargo_dir, rustup_dir, *extra)):
    if path.exists():
      args += ["--ro-bind", str(path), str(path)]
  args += ["--ro-bind" if readonly else "--bind", str(work), str(work), "--chdir", str(cwd or work)]
  if data:
    args += ["--ro-bind", str(data), str(data)]
  if output:
    args += ["--bind", str(output), str(output)]
  return [*args, "--remount-ro", "/", "--", *map(str, argv)]


def extraction_failure(tool, output, status):
  output = ANSI_SGR.sub("", output).strip()
  if primary := EXTRACTION_ERROR.search(output):
    output = output[primary.start():].split("\nUncaught exception:", 1)[0].strip()
  if len(output) > 4400:
    output = output[:3200].rstrip() + "\n[Output shortened]\n" + output[-1100:].lstrip()
  headline = f"{tool} failed with exit status {status}."
  return f"{headline}\n{output}" if output else headline


def extractor_source_context(diagnostics):
  if diagnostics.startswith("Aeneas failed "):
    tool, locations = "Aeneas", AENEAS_LOCATION
    root = Path(os.environ.get("DEMO_AENEAS_SOURCE", AENEAS.parent.parent / "src"))
  elif diagnostics.startswith("Charon failed "):
    tool, locations = "Charon", CHARON_LOCATION
    root = Path(os.environ.get("DEMO_CHARON_SOURCE", CHARON.parent.parent / "charon/src"))
  else:
    return ""
  root = root.resolve()
  excerpts = []
  for name, raw_line in islice(dict.fromkeys(locations.findall(diagnostics)), 3):
    relative = Path(name)
    if relative.is_absolute() or ".." in relative.parts:
      continue
    path = (root / relative).resolve()
    if not path.is_relative_to(root) or not path.is_file():
      continue
    line = int(raw_line)
    if not 1 <= line <= 100_000:
      continue
    start = max(1, line - 8)
    try:
      with path.open(encoding="utf-8", errors="replace") as source:
        lines = list(islice(source, start - 1, line + 8))
    except OSError:
      continue
    if len(lines) <= line - start:
      continue
    numbered = "".join(f"{number}: {text.rstrip()[:240]}\n" for number, text in enumerate(lines, start))
    excerpts.append(f"{tool} src/{relative}:{line}\n{numbered.rstrip()}")
  return "\n\n".join(excerpts)


def run(argv, log, *, cwd=None, env=None, timeout=180, on_line=None, secret="", limit_memory=True,
        cancel=None, extraction_tool=None, check_deadline=None, file_limit_mib=256):
  check_cancelled(cancel)
  log.parent.mkdir(parents=True, exist_ok=True)
  # prlimit bounds generated binaries and compiler output. The process group is
  # killed as a unit on timeout.
  executable = Path(argv[0]).name
  memory = ["--as=17179869184"] if limit_memory else []
  argv = ["prlimit", *memory, f"--fsize={file_limit_mib * 1024**2}", "--core=0", "--", *map(str, argv)]
  truncated = False
  with log.open("w", encoding="utf-8") as output:
    raw = log.with_suffix(".output.tmp")
    with raw.open("wb") as stream:
      child = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                               stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
    try:
      deadline = time.monotonic() + timeout if timeout is not None else None
      pending_line = ""
      with raw.open("rb") as stream:
        while True:
          check_cancelled(cancel)
          line = stream.readline(65536)
          if line:
            text = line.decode(errors="replace")
            if secret:
              text = text.replace(secret, "[redacted]")
            if output.tell() < 2_000_000:
              output.write(text)
            else:
              truncated = True
            if on_line:
              pending_line += text
              if line.endswith(b"\n") or len(pending_line) >= 65536:
                on_line(pending_line.rstrip())
                pending_line = ""
          elif child.poll() is not None:
            if on_line and pending_line:
              on_line(pending_line.rstrip())
            break
          else:
            time.sleep(.15)
          if check_deadline:
            check_deadline()
          if deadline is not None and time.monotonic() >= deadline:
            raise TimeoutError(f"{executable} timed out after {timeout}s.")
    finally:
      if child.poll() is None:
        os.killpg(child.pid, signal.SIGKILL)
        child.wait()
      raw.unlink(missing_ok=True)
    if truncated:
      output.write("\n[Log truncated]\n")
  if child.returncode:
    output = log.read_text(errors="replace")
    if child.returncode in (-signal.SIGXFSZ, 128 + signal.SIGXFSZ):
      output = f"Process exceeded its {file_limit_mib:,} MiB per-file limit.\n{output}"
    if extraction_tool:
      raise ExtractionError(extraction_failure(extraction_tool, output, child.returncode))
    tail = output[-4500:].strip()
    raise ValueError(tail or f"Process exited with status {child.returncode}.")


def build_release(crate, logs, cancel):
  binary = "demo_query"
  try:
    run(sandbox(crate, ["cargo", "build", "--offline", "--release", "--bin", binary]),
        logs / "rust-build.log", timeout=RUST_BUILD_TIMEOUT, cancel=cancel)
  except TimeoutError as error:
    raise TimeoutError(f"Rust release build timed out after {RUST_BUILD_TIMEOUT}s.") from error
  return crate / "target/release" / binary


def measure(crate, dataset, logs, *, on_stage, cancel=None):
  from .bench import BENCH_PROGRESS_PREFIX, RUNS, rust_time
  on_stage(f"Waiting for the Rust benchmark slot ({RUST_QUEUE_TIMEOUT}s limit)…")
  with build_slot(cancel, timeout=RUST_QUEUE_TIMEOUT):
    on_stage(f"Building Rust in release mode ({RUST_BUILD_TIMEOUT}s limit)…")
    binary = build_release(crate, logs, cancel)
    on_stage(f"Measuring five in-memory Rust runs ({RUST_RUN_TIMEOUT}s per query)…")
    phase = "Loading Rust input tables"
    phase_limit = RUST_SETUP_CLEANUP_TIMEOUT
    phase_deadline = time.monotonic() + phase_limit
    next_run = 0
    query_running = False

    def progress(line):
      nonlocal phase, phase_limit, phase_deadline, next_run, query_running
      if not line.startswith(BENCH_PROGRESS_PREFIX):
        return
      stage = line.removeprefix(BENCH_PROGRESS_PREFIX)
      measured = re.match(rf"Measuring run (\d+) of {RUNS}\b", stage)
      started = 0 if stage == "Warming up Rust" else int(measured[1]) if measured else None
      completed = re.match(r"(?:Warm-up completed|Completed run (\d+)) in (\d+) ns\b", stage)
      if not query_running and started == next_run and next_run <= RUNS:
        query_running = True
        phase = stage.split(". ", 1)[0]
        phase_limit = RUST_RUN_TIMEOUT
        phase_deadline = time.monotonic() + phase_limit
      elif query_running and completed and int(completed[1] or 0) == next_run:
        if int(completed[2]) > RUST_RUN_TIMEOUT * 1_000_000_000:
          raise TimeoutError(f"{phase} exceeded the {RUST_RUN_TIMEOUT}s query limit.")
        query_running = False
        next_run += 1
        phase = "Cleaning up Rust query results"
        phase_limit = RUST_SETUP_CLEANUP_TIMEOUT
        phase_deadline = time.monotonic() + phase_limit
      elif stage != "Loading Rust input tables":
        return
      on_stage(f"{stage}…")

    def check_deadline():
      if time.monotonic() >= phase_deadline:
        raise TimeoutError(f"{phase} timed out after {phase_limit}s.")

    run(sandbox(crate, [binary, dataset], readonly=True, data=dataset, benchmark_progress=True),
        logs / "rust-run.log", timeout=None, on_line=progress, cancel=cancel, check_deadline=check_deadline)
  return rust_time(logs / "rust-run.log")


def check_projected_results(query, columns, crate, dataset, report, *, on_stage, cancel=None):
  from .bench import compare_projected_rows, duckdb
  on_stage("Waiting for the Rust benchmark slot to compare results…")
  with build_slot(cancel, timeout=RUST_QUEUE_TIMEOUT):
    binary = build_release(crate, report, cancel)
    on_stage("Running Rust once and comparing sorted projected rows with DuckDB…")
    with tempfile.TemporaryDirectory(prefix="result-check-", dir=report) as temporary:
      work = Path(temporary)
      rows = work / "rust.tsv"
      run(sandbox(crate, [binary, dataset, rows], readonly=True, data=dataset, output=work),
          report / "rust-result.log", timeout=RUST_RUN_TIMEOUT, cancel=cancel,
          file_limit_mib=RESULT_CHECK_FILE_LIMIT_MIB)
      try:
        result = compare_projected_rows(query, columns, dataset, rows, work)
      except duckdb.Error as error:
        raise ValueError(f"DuckDB result comparison failed: {error}") from error
      check_cancelled(cancel)
      return result


def extract(crate, destination, report_dir, *, cancel=None):
  check_cancelled(cancel)
  for tool in (CHARON, AENEAS):
    if not tool.is_file():
      raise ValueError(f"Extraction tool missing: {tool}. Set CHARON and AENEAS on the server.")
  destination.mkdir(parents=True)
  report_dir.mkdir(parents=True, exist_ok=True)
  # This directory is created inside the sandbox's writable crate mount.
  work = crate / ".extract"
  shutil.rmtree(work, ignore_errors=True)
  work.mkdir()
  llbc = work / "candidate.llbc"
  run(sandbox(crate, [CHARON, "cargo", "--preset=aeneas", "--start-from", "demo_query::run",
                      "--dest-file", llbc, "--", "--release", "--lib"], extra=[CHARON.parent], charon=True),
      report_dir / "charon.log", timeout=300, cancel=cancel, extraction_tool="Charon")
  run(sandbox(crate, [AENEAS, "-backend", "lean", "-no-progress-bar", "-abort-on-error",
                      "-diagnose-translation", "-namespace", "DemoQuery", llbc, "-dest", work],
              extra=[AENEAS.parent]), report_dir / "aeneas.log", timeout=300, cancel=cancel,
      extraction_tool="Aeneas")
  generated = work / "Candidate.lean"
  path = destination / "Generated.lean"
  shutil.copyfile(generated, path)
  source = path.read_text()
  if match := PLACEHOLDERS.search(source):
    line = source.count("\n", 0, match.start()) + 1
    raise ExtractionError(f"Generated Lean contains a placeholder at line {line}: {match[0].strip()[:240]}")
  audit_generated(path, "DemoQuery.run", report_dir, cancel=cancel)
  return path


def audit_generated(path, entry, report_dir, *, cancel=None):
  check_cancelled(cancel)
  lake = Path(subprocess.check_output(["elan", "which", "lake"], cwd=LEAN, text=True,
                                     timeout=30).strip()).resolve()
  work = path.parent
  extra = [lake.parent.parent, LEAN / ".lake/packages", LEAN / ".lake/config",
           *(LEAN / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))]
  options = ["env", f"LEAN_PATH={work}", lake, "env", "lean", "-j", "2", "-R", work]
  run(sandbox(work, [*options, "-o", work / "Generated.olean", path], extra=extra, cwd=LEAN),
      report_dir / "lean-build.log", cancel=cancel)
  audit = work / "Audit.lean"
  audit.write_text(f"import Generated\n#print axioms {entry}\n")
  log = report_dir / "axioms.log"
  run(sandbox(work, [*options, audit], extra=extra, cwd=LEAN), log, cancel=cancel)
  check_cancelled(cancel)
  text = log.read_text()
  match = re.search(rf"(?m)^'{re.escape(entry)}' depends on axioms: (\[[^\]]*\])", text)
  if match:
    dependencies = {name.strip() for name in match[1][1:-1].split(",") if name.strip()}
  elif f"'{entry}' does not depend on any axioms" in text:
    dependencies = set()
  else:
    raise ValueError(f"Lean did not report axiom dependencies for {entry}.")
  (report_dir / "report.json").write_text(json.dumps(
    {"entry_point": entry, "axioms": sorted(dependencies), "audit_log": log.name}, indent=2) + "\n")
  if unexpected := dependencies - ALLOWED_AXIOMS:
    raise ExtractionError(f"{entry} depends on {', '.join(sorted(unexpected))}.")


def proof_workspace(query, crate, generated, workspace):
  """Stage the launcher and only the shared Lean inputs it needs."""
  path = query.proof_target
  target = workspace / "lean" / path
  if not generated.is_file():
    raise ValueError(f"Missing audited extraction: {generated}")
  columns = joblight_columns(query, table_columns())
  contracts = import_module("scripts.contract.gen-joblight-contracts")
  module = ".".join(path.parts)
  spec, contract = contracts.render_demo_compact_catalog(
    query.number, module, query.sql, generated.read_text(), columns)
  workspace.mkdir()
  for name in ("Cargo.toml", "Cargo.lock"):
    shutil.copyfile(crate / name, workspace / name)
  shutil.copytree(crate / "src", workspace / "src")
  (workspace / "src/joblight").mkdir(exist_ok=True)
  shutil.copyfile(ROOT / "src/joblight/joblight.sql", workspace / "src/joblight/joblight.sql")
  shutil.copyfile(ROOT / "src/joblight/joblight_no_agg.sql", workspace / "src/joblight/joblight_no_agg.sql")
  shutil.copyfile(ROOT / "AGENTS.md", workspace / "AGENTS.md")
  shutil.copytree(ROOT / "scripts", workspace / "scripts",
                  ignore=shutil.ignore_patterns("__pycache__"))
  isolated_lean = workspace / "lean"
  isolated_lean.mkdir()
  for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
    shutil.copyfile(LEAN / name, isolated_lean / name)
  shared = LEAN / "VerifiedBespoke"
  shutil.copytree(shared, isolated_lean / "VerifiedBespoke",
                  ignore=lambda folder, names: {"Joblight", "TPC_H", "Tpch"} & set(names)
                  if Path(folder) == shared else set())
  target.mkdir(parents=True)
  shutil.copyfile(generated, target / "Generated.lean")
  (target / "Spec.lean").write_text(spec)
  (target / "Contract.lean").write_text(contract)
  (workspace / "joblight-columns.json").write_text(json.dumps(columns))
  deps = isolated_lean / ".lake"
  deps.mkdir()
  (deps / "packages").symlink_to(LEAN / ".lake/packages", target_is_directory=True)


def proof_environment():
  env = {name: value for name, value in os.environ.items()
         if name in {"HOME", "LANG", "ELAN_HOME", "RUSTUP_HOME", "CARGO_HOME", "SSL_CERT_FILE", "SSL_CERT_DIR"}}
  env["PATH"] = os.pathsep.join((os.environ.get("PATH", os.defpath), str(Path.home() / ".local/bin")))
  return env


def check_proof_inputs(query, workspace, on_line):
  launcher = workspace / "scripts/proof/prove-joblight.py"
  command = [sys.executable, launcher, "--implementation", "demo", "--query", str(query.number),
             "--prepare-only"]
  run(command,
      workspace / "proof-setup.log",
      cwd=workspace, env=proof_environment(), timeout=3600, on_line=on_line, limit_memory=False)


def run_proof_launcher(query, workspace, on_line, on_usage, *, model, effort, rates):
  env = proof_environment()
  if not shutil.which("codex", path=env["PATH"]):
    raise ValueError("Codex CLI was not found. Install it on the server or add it to PATH.")
  launcher = workspace / "scripts/proof/prove-joblight.py"
  secret = key()
  env["FOUNDRY_API_KEY"] = secret
  prices = json.dumps({tier: float(rate) for tier, rate in rates.items()})
  command = [sys.executable, launcher, "--implementation", "demo", "--query", str(query.number),
             "--no-publish", "--model", model, "--effort", effort,
             "--pricing-json", prices,
             "--provider", "azure", "--foundry-url", endpoint()]
  results = workspace / "results/proof-runs"
  previous = set(results.glob("**/summary.json"))
  failure = None
  with tempfile.TemporaryDirectory(prefix="proof-usage-", dir=workspace) as temporary:
    usage_log = Path(temporary) / "usage.jsonl"
    offset = 0

    def record_usage():
      nonlocal offset
      if not usage_log.is_file():
        return
      with usage_log.open("rb") as stream:
        stream.seek(offset)
        while (line := stream.readline()).endswith(b"\n"):
          on_usage(json.loads(line))
          offset = stream.tell()

    def progress(line):
      if line == "Model usage reported.":
        record_usage()
      on_line(line)

    try:
      run([*command, "--usage-log", usage_log], workspace / "proof.log", cwd=workspace,
          env=env, timeout=3600, on_line=progress, secret=secret, limit_memory=False)
    except ValueError as error:
      failure = error
    finally:
      record_usage()
  summaries = set(results.glob("**/summary.json")) - previous
  if len(summaries) != 1:
    if failure is not None:
      raise failure
    raise ValueError("The proof launcher did not produce a unique run report.")
  summary = json.loads(next(iter(summaries)).read_text())
  if summary.get("counterexample_verified"):
    return summary["counterexample_theorem"]
  if summary.get("error"):
    raise ValueError(summary["error"])
  if failure is not None:
    raise failure
  if not summary["proof_verified"]:
    raise ValueError("The launcher did not report a verified proof.")


if __name__ == "__main__" and sys.argv[1:] == ["--foundry-request"]:
  try:
    result = foundry_request(sys.stdin.buffer.read())
  except (OSError, ValueError) as error:
    result = {"error": str(error)}
  json.dump(result, sys.stdout)
