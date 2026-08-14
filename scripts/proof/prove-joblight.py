#!/usr/bin/env python3
"""Run and measure a Codex proof attempt for an extracted JOB-light query."""
import argparse
from contextlib import ExitStack
from datetime import datetime, timezone
import fcntl
import getpass
import hashlib
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time

# Support direct execution from any working directory.
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.misc.joblight_targets import METHODS, ROOT, compact_entries, full_entries

contracts = import_module("scripts.contract.gen-joblight-contracts")
publication = import_module("scripts.git.joblight-publication")
lean_timing = import_module("scripts.time.joblight-lean-timing")

LEAN = ROOT / "lean"
MODEL = "gpt-6.2-sol"
EFFORT = "medium"
# Standard short-context USD per million tokens. The CLI reports turn totals.
PRICES = {"input": 2.0, "cached_input": 0.10, "cache_write_input": 2.50, "output": 10.0}
PRICING_URL = "https://developers.openai.com/api/docs/models/gpt-6.2-sol"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PLACEHOLDER = re.compile(r"(?m)^\s*(?:axiom|opaque)\b|\b(?:sorry|admit)\b")
USAGE_FIELDS = ("input_tokens", "cached_input_tokens", "output_tokens",
        "reasoning_output_tokens", "cache_write_input_tokens")
KEY_NAMES = ("CODEX_API_KEY", "OPENAI_API_KEY")
LEAN_MCP_TOOLS = (
  "lean_goal", "lean_term_goal", "lean_diagnostic_messages", "lean_hover_info",
  "lean_file_outline", "lean_local_search", "lean_declaration_file",
)


def extracted_entry(source, implementation, query, layout):
  namespaces = re.findall(r"(?m)^namespace (joblight(?:_[A-Za-z0-9_]+)?)$", source)
  module = implementation.replace("-", "_")
  compact = compact_entries(implementation).get(query) if layout == "CompactRow" else None
  function = compact.function if compact else f"q{query}"
  rust_submodule = compact.module if compact else full_entries(implementation).get(query)
  if rust_submodule is None:
    raise ValueError(f"no Rust entry point for {implementation} Q{query} {layout}")
  submodule = re.escape(rust_submodule.replace("::", "."))
  wrappers = re.findall(
    rf"(?m)^def[ \t]+({module}\.{submodule}\.{re.escape(function)})(?=[ \t\n])", source)
  if len(namespaces) != 1 or len(wrappers) != 1:
    raise ValueError(f"cannot identify a unique extracted entry point for {implementation} Q{query}")
  return namespaces[0], f"{namespaces[0]}.{wrappers[0]}"


def create_run_directory(results, started_at):
  results.mkdir(parents=True, exist_ok=True)
  name = started_at.strftime("run-%Y%m%dT%H%M%S.%fZ")
  directory = results / name
  suffix = 0
  while True:
    try:
      directory.mkdir(mode=0o700)
      return directory
    except FileExistsError:
      suffix += 1
      directory = results / f"{name}-{suffix:04d}"


def prepare_generated_sources(target, query, implementation, lean_module, namespace, entry, source):
  """Create missing SQL-derived inputs, or reject stale files without overwriting them."""
  sql = ROOT / contracts.SQL_SOURCE
  statements = [line.strip() for line in sql.read_text().splitlines() if line.strip()]
  if query > len(statements):
    raise ValueError(f"no SQL statement for Q{query} in {contracts.SQL_SOURCE}")
  spec_file, contract_file = target / "Spec.lean", target / "Contract.lean"
  render = (contracts.render_compact_catalog if lean_module.endswith(".CompactRow")
            else contracts.render_catalog)
  spec, contract = render(query, implementation, lean_module, namespace, entry,
                          statements[query - 1], source)
  outputs = {spec_file: spec, contract_file: contract}
  for path, expected in outputs.items():
    if path.exists() and path.read_text() != expected:
      raise ValueError(f"{path.relative_to(ROOT)} differs from generated SQL input. "
              "Review it before replacing it.")
  for path, expected in outputs.items():
    if not path.exists():
      try:
        with path.open("x") as out:
          out.write(expected)
      except FileExistsError:
        if path.read_text() != expected:
          raise ValueError(f"{path.relative_to(ROOT)} changed during generation")
      print(f"Generated {path.relative_to(ROOT)}", flush=True)
  return sql


def proof_permissions(target, protected, scratch):
  # Open the proof folder and Lake's build outputs for writing. More specific
  # read rules protect contracts, abstractions, and generated code inside it.
  paths = {
    ":slash_tmp": "write",
    ":tmpdir": "write",
    str(ROOT): "read",
    str(target): "write",
    str(scratch): "write",
    str(LEAN / ".lake" / "build"): "write",
    str(LEAN / ".lake" / "config"): "write",
  }
  paths.update({str(path): "read" for path in protected})
  filesystem = ", ".join(f'{json.dumps(path, ensure_ascii=False)} = "{mode}"'
             for path, mode in paths.items())
  return [
    "-c", 'approval_policy="never"',
    "-c", 'default_permissions="joblight-proof"',
    "-c", 'permissions.joblight-proof.extends=":read-only"',
    "-c", 'permissions.joblight-proof.filesystem={' + filesystem + '}',
  ]


def protected_files(target):
  shared = LEAN / "VerifiedBespoke"
  protected = [target / "Generated.lean", shared / "Abstraction.lean", shared / "Relational.lean"]
  protected.extend((shared / "Relational").rglob("*.lean"))
  pending = [target / "Spec.lean", target / "Contract.lean", target / "Auxs" / "Spec.lean"]
  seen = set(protected)
  while pending:
    path = pending.pop()
    if path in seen or not path.is_file():
      continue
    seen.add(path)
    protected.append(path)
    for module in re.findall(r"(?m)^(?:public[ \t]+)?import[ \t]+([\w.]+)", path.read_text()):
      pending.append(LEAN.joinpath(*module.split(".")).with_suffix(".lean"))
  return protected


SANDBOX_PROBE = """
import errno
import os
from pathlib import Path
import sys

allowed, scratch, protected, outside, *real_inputs = map(Path, sys.argv[1:])
for fixture in (allowed, scratch):
    fixture.write_text("updated")
    fixture.with_name("created").write_text("created")

def must_deny(operation, fixture, action, *, mountpoint=False):
    try:
        result = operation()
    except OSError as error:
        blocked = (errno.EACCES, errno.EPERM, errno.EROFS)
        if mountpoint:
            blocked += (errno.EBUSY,)
        if error.errno not in blocked:
            raise
    else:
        if isinstance(result, int):
            os.close(result)
        raise SystemExit(f"sandbox allowed {action}: {fixture}")
    print(f"Blocked {action}: {fixture}", flush=True)

for fixture in (protected, outside, *real_inputs):
    # A successful open would prove the file writable without changing it.
    must_deny(lambda: os.open(fixture, os.O_WRONLY), fixture, "opening for write")
# Linux may report EBUSY when a protected file is a read-only bind mount.
must_deny(protected.unlink, protected, "removing the protected fixture", mountpoint=True)
must_deny(lambda: protected.rename(protected.with_name("renamed")), protected,
          "renaming the protected fixture", mountpoint=True)
new_outside = outside.with_name("created")
must_deny(lambda: os.open(new_outside, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600),
          new_outside, "creating a file outside the proof folder")
"""


def check_sandbox(target, protected, env, *, scratch=None, log=None):
  """Exercise Codex's OS sandbox without starting a model or writing real proof files."""
  results = ROOT / "results"
  results.mkdir(exist_ok=True)
  with ExitStack() as stack:
    inside = Path(stack.enter_context(tempfile.TemporaryDirectory(
      prefix=".proof-sandbox-", dir=target)))
    outside = Path(stack.enter_context(tempfile.TemporaryDirectory(
      prefix="proof-sandbox-", dir=results)))
    if scratch is None:
      scratch = outside / "scratch"
      scratch.mkdir()
    scratch_probe = Path(stack.enter_context(tempfile.TemporaryDirectory(
      prefix=".proof-sandbox-", dir=scratch)))
    allowed = (inside / "allowed", scratch_probe / "allowed")
    locked = inside / "locked"
    outside_file = outside / "outside"
    for fixture in (*allowed, locked, outside_file):
      fixture.write_text("original")

    command = [
      "codex", "sandbox", *proof_permissions(target, [*protected, locked], scratch),
      "--permission-profile", "joblight-proof", "--cd", str(ROOT),
      "--", sys.executable, "-c", SANDBOX_PROBE,
      *map(str, (*allowed, locked, outside_file, *protected)),
    ]
    result = subprocess.run(command, cwd=ROOT, env=env, check=False,
                stdout=log, stderr=subprocess.STDOUT if log else None)
    if result.returncode != 0:
      print("Sandbox check failed before all filesystem assertions passed.",
         file=log or sys.stderr)
      return 1
    if (any(fixture.read_text() != "updated"
        or fixture.with_name("created").read_text() != "created"
        for fixture in allowed)
        or locked.read_text() != "original" or outside_file.read_text() != "original"
        or locked.with_name("renamed").exists()
        or outside_file.with_name("created").exists()):
      print("Sandbox check failed: fixture contents changed unexpectedly.",
         file=log or sys.stderr)
      return 1
  print("Codex sandbox allowed proof and scratch writes and denied all protected writes.",
     file=log or sys.stdout)
  return 0


def cost(usage):
  cached = usage["cached_input_tokens"]
  written = usage["cache_write_input_tokens"]
  uncached = max(0, usage["input_tokens"] - cached - written)
  return round((uncached * PRICES["input"] + cached * PRICES["cached_input"]
         + written * PRICES["cache_write_input"]
         + usage["output_tokens"] * PRICES["output"]) / 1_000_000, 10)


def report_metrics(report, metrics, start, timing_log):
  usage = metrics["usage_events"]
  no_usage = None if report["codex_started"] else 0
  totals = metrics if usage else {**metrics, **dict.fromkeys(USAGE_FIELDS, no_usage)}
  return {
    **totals,
    "elapsed_seconds": round(time.monotonic() - start, 3),
    "lean_timing": lean_timing.summarize(timing_log),
    "estimated_cost_usd": cost(metrics) if usage else no_usage,
    "cost_basis": "Standard short-context text-token estimate using reported usage",
    "pricing_usd_per_million": PRICES,
    "pricing_url": PRICING_URL,
  }


def proof_source_digest(target, sources):
  hashes = {path.relative_to(target).as_posix(): hashlib.sha256(contents).hexdigest()
            for path, contents in sources.items()}
  return hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()


def store_proof_summary(target, sources, report, metrics, start, timing_log):
  summary = {**report, **report_metrics(report, metrics, start, timing_log),
             "proof_source_sha256": proof_source_digest(target, sources)}
  for key in ("publication", "thread_id"):
    summary.pop(key, None)
  path = target / "ProofRunSummary.json"
  with tempfile.TemporaryDirectory(dir=target) as work:
    candidate = Path(work) / path.name
    candidate.write_text(json.dumps(summary, indent=2) + "\n")
    candidate.replace(path)
  return path


def lean_mcp_python(env):
  executable = shutil.which("lean-lsp-mcp", path=env.get("PATH"))
  if not executable:
    raise ValueError("--lean-mcp requires lean-lsp-mcp on PATH")
  with Path(executable).open("rb") as script:
    header = script.readline(4096)
  interpreter = shlex.split(header[2:].decode()) if header.startswith(b"#!") else []
  if interpreter and Path(interpreter[0]).name == "env":
    interpreter = interpreter[1:]
    if interpreter[:1] == ["-S"]:
      interpreter = interpreter[1:]
  if not interpreter or not Path(interpreter[0]).name.startswith("python"):
    raise ValueError("--lean-mcp requires a Python lean-lsp-mcp launcher on PATH")
  python = shutil.which(interpreter[0], path=env.get("PATH"))
  if not python:
    raise ValueError("the lean-lsp-mcp Python interpreter is missing")
  interpreter[0] = python
  return interpreter


def lean_mcp_options(interpreter, permissions, scratch):
  args = [
    "-u", "CODEX_API_KEY", "-u", "OPENAI_API_KEY",
    "codex", "sandbox", *permissions, "--permission-profile", "joblight-proof",
    "--cd", str(LEAN), "--", "/usr/bin/env",
    f"LEAN_PROJECT_PATH={LEAN}", f"TMPDIR={scratch}",
    *interpreter, str(ROOT / "scripts/proof/lean-proof-mcp.py"),
  ]
  settings = {
    "command": "/usr/bin/env",
    "args": args,
    "enabled_tools": LEAN_MCP_TOOLS,
    "required": True,
    "startup_timeout_sec": 45,
  }
  options = []
  for name, value in settings.items():
    options.extend(("-c", f"mcp_servers.joblight_lean.{name}={json.dumps(value)}"))
  return options


def run_codex(prompt, key, env, directory, metrics, permissions, mcp_options):
  command = [
    "codex", "exec", "--json", "--ephemeral", "--ignore-user-config",
    "--model", MODEL, *permissions, *mcp_options,
    "-c", f'model_reasoning_effort="{EFFORT}"',
    "-c", 'shell_environment_policy.filters={CODEX_API_KEY="exclude", OPENAI_API_KEY="exclude"}',
    "-c", f'shell_environment_policy.set.PATH={json.dumps(env["PATH"])}',
    "--cd", str(ROOT), "-",
  ]
  with (directory / "events.jsonl").open("w", buffering=1) as events, (
    directory / "codex.log"
  ).open("w", buffering=1) as log, tempfile.TemporaryFile(mode="w+") as prompt_file:
    prompt_file.write(prompt)
    prompt_file.seek(0)
    process = subprocess.Popen(
      command, cwd=ROOT, env={**env, "CODEX_API_KEY": key},
      stdin=prompt_file, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
      text=True, encoding="utf-8", errors="replace", start_new_session=True,
    )
    try:
      for line in process.stdout:
        line = line.replace(key, "[redacted]")
        try:
          event = json.loads(line)
          if not isinstance(event, dict):
            raise ValueError
        except ValueError:
          log.write(line)
          print(line, end="", flush=True)
          continue
        events.write(line)
        kind = event.get("type")
        if kind == "turn.completed":
          usage = event.get("usage", {})
          if all(isinstance(usage.get(name), int) for name in ("input_tokens", "output_tokens")):
            metrics["usage_events"] += 1
            for name in USAGE_FIELDS:
              metrics[name] += usage.get(name) or 0
        elif kind == "thread.started":
          metrics["thread_id"] = event.get("thread_id")
        elif kind in ("error", "turn.failed"):
          print(line, end="", flush=True)
        elif kind in ("item.started", "item.completed"):
          item = event.get("item", {})
          if kind == "item.started" and item.get("type") == "command_execution":
            print(item.get("command", ""), flush=True)
          if kind == "item.completed" and item.get("type") == "agent_message":
            print(item.get("text", ""), flush=True)
      return process.wait()
    except KeyboardInterrupt:
      if process.poll() is None:
        os.killpg(process.pid, signal.SIGINT)
        try:
          process.wait(timeout=10)
        except subprocess.TimeoutExpired:
          os.killpg(process.pid, signal.SIGKILL)
          process.wait()
      raise
    finally:
      process.stdout.close()


def build_lean(module, log, env):
  lake_dir = LEAN / ".lake"
  lake_dir.mkdir(exist_ok=True)
  with (lake_dir / "proof-launcher-build.lock").open("a") as lock, log.open("w") as output:
    fcntl.flock(lock, fcntl.LOCK_EX)
    subprocess.run(["lake", "build", module], cwd=LEAN, env=env,
                   stdout=output, stderr=subprocess.STDOUT, check=True)


def contract_namespace(solution):
  return f"{solution.rsplit('.', 1)[0]}.ProofContract"


def prepare_contract(contract_module, contract, solution, directory, env):
  """Typecheck the frozen solution type and predicate independently of the candidate."""
  expected = directory / "Contract.lean"
  namespace = contract_namespace(solution)
  expected.write_text(
    contract + f"\n#check fun (solution : {namespace}.ExpectedSolution) =>\n"
    f"  solution.hyp = {namespace}.expectedHyp\n"
  )
  log_path = directory / "contract-check.log"
  build_lean(contract_module, log_path, env)
  with log_path.open("a") as log:
    subprocess.run(["lake", "env", "lean", str(expected)], cwd=LEAN, env=env,
           stdout=log, stderr=subprocess.STDOUT, check=True)
  print(f"Fixed solution contract checked: {expected}", flush=True)


def require_fresh_extraction(implementation, query, layout, directory, env, report):
  log = directory / "extraction-check.log"
  print(f"Re-extracting {implementation} Q{query}; log {log}", flush=True)
  command = [
    sys.executable, str(ROOT / "scripts/extraction/extract-joblight.py"), implementation,
    "--queries", str(query), "--input-layout", layout,
    "--check-generated", str(directory / "extraction"),
  ]
  with log.open("w") as output:
    result = subprocess.run(
      command,
      cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT, check=False,
    )
  extraction = directory / "extraction" / f"q{query}"
  timing_file = extraction / "timings.json"
  if timing_file.is_file():
    timings = json.loads(timing_file.read_text())
    report["extraction_seconds"] = timings
    durations = ", ".join(f"{tool} {timings[key]:.3f} s"
                          for key, tool in (("charon", "Charon"), ("aeneas", "Aeneas"))
                          if key in timings)
    print(f"Extraction time for Q{query}: {durations}", flush=True)
  if result.returncode != 0:
    raise RuntimeError(f"fresh extraction check failed; see {log}")
  return json.loads((extraction / "axioms.json").read_text())


def load_contract(target, query, implementation, lean_module, namespace, entry, source, protected):
  contract_file = target / "Contract.lean"
  spec_file = target / "Spec.lean"
  header = (contracts.COMPACT_CATALOG_HEADER if lean_module.endswith(".CompactRow")
            else contracts.CATALOG_HEADER)
  generated_contract = any(
    path.is_file() and path.read_text().startswith(header)
    for path in (spec_file, contract_file)
  )
  if generated_contract or not contract_file.is_file():
    sql = prepare_generated_sources(target, query, implementation, lean_module, namespace, entry, source)
    protected.extend((sql, spec_file, contract_file))
  contract = contract_file.read_text()
  names = re.findall(r"(?m)^-- Proof solution: ([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+)[ \t]*$", contract)
  if len(names) != 1:
    raise ValueError(f"{contract_file} must have one '-- Proof solution: <qualified name>' line")
  if PLACEHOLDER.search(contract):
    raise ValueError("the contract must be free of proof placeholders")
  return contract, names[0]


def audit_axioms(audit, names, log, env):
  result = subprocess.run(["lake", "env", "lean", str(audit)], cwd=LEAN, env=env,
                          capture_output=True, text=True, check=False)
  log.write_text(result.stdout + result.stderr)
  if result.returncode != 0:
    raise RuntimeError(f"Lean axiom audit failed; see {log}")
  checks = {}
  for name in names:
    match = re.search(rf"(?m)^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]$", result.stdout)
    if match:
      axioms = {x.strip() for x in match[1].split(",") if x.strip()}
    elif f"'{name}' does not depend on any axioms" in result.stdout:
      axioms = set()
    else:
      raise RuntimeError(f"missing axiom report for {name}; see {log}")
    if axioms - ALLOWED_AXIOMS:
      raise RuntimeError(f"unexpected axioms for {name}: {', '.join(sorted(axioms - ALLOWED_AXIOMS))}")
    checks[name] = sorted(axioms)
  return checks


def verify(lean_module, contract, solution, entry, directory, env):
  audit = directory / "Audit.lean"
  namespace = contract_namespace(solution)
  audit.write_text(
    f"import Lean\nimport {lean_module}.Correctness\n{contract}\n"
    "run_cmd Lean.Elab.Command.liftTermElabM do\n"
    f"  let actual ← Lean.getConstInfo ``{solution}\n"
    "  unless ← Lean.Meta.isDefEq actual.type "
    f"(Lean.mkConst ``{namespace}.ExpectedSolution) do\n"
    '    throwError "solution type does not match the fixed contract"\n'
    f"  let hypothesis := Lean.Expr.proj ``CorrectnessSolution 0 (Lean.mkConst ``{solution})\n"
    "  unless ← Lean.Meta.isDefEq hypothesis "
    f"(Lean.mkConst ``{namespace}.expectedHyp) do\n"
    '    throwError "solution hypothesis does not match the fixed contract"\n'
    f"#print axioms {entry}\n#print axioms {solution}\n"
  )
  print(f"Building {lean_module}.Correctness", flush=True)
  build_lean(f"{lean_module}.Correctness", directory / "lean-build.log", env)
  return audit_axioms(audit, (entry, solution), directory / "axioms.log", env)


def proof_prompt(entry, query, implementation, layout, solution, proof, scratch, lean_module, contract):
  namespace = contract_namespace(solution)
  if layout == "CompactRow":
    inputs = "Use the fixed compact input abstraction and SQL specification from Spec.lean."
  else:
    inputs = "Use the existing SQL and full-field abstractions."
  return f"""Prove total correctness of `{entry}` for JOB-light Q{query}, {implementation}.
Read AGENTS.md and use lean/VerifiedBespoke/Basic.lean as a methodological reference.
The selected input layout is `{layout}`.
Use checked-in FOL semantics and the selected extraction. Establish both soundness
(every emitted tuple satisfies the FOL query) and completeness (every FOL answer
is represented in the output). Compose them in the `refines` field of the
`CorrectnessSolution` definition `{solution}`. Explain both directions as
named lemmas or in a membership equivalence.
{inputs}
Import `{lean_module}.Contract` and declare `{solution}` with type
`{namespace}.ExpectedSolution`. Set `hyp := {namespace}.expectedHyp`
and supply the proof in `refines`.
Use Aeneas proofs of termination and checked operations.
Work in `{proof.relative_to(ROOT)}` and the same layout folder's `Auxs/` directory.
Put temporary Lean checks in the writable `{scratch.relative_to(ROOT)}` folder.
For a temporary `Audit.lean` there, run
`lake env lean {shlex.quote(str(scratch / "Audit.lean"))}` from lean/.
Preserve generated code, Rust source, existing proof contracts, and FOL semantics.
Do not add axioms, opaque stubs, sorry, admit, or changes outside this proof.
Leave commits and pushes to the proof launcher after its verification checks pass.
If a complete proof is already present, verify it and report that it existed.
Run `lake build {lean_module}.Correctness` from lean/ and audit the entry point and solution.
If blocked, report the precise remaining Lean goals.

Trusted Lean check (the launcher imports {lean_module}.Correctness):
{contract}
"""


def main():
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("--implementation", required=True, choices=METHODS)
  parser.add_argument("--query", type=int, default=1)
  parser.add_argument("--input-layout", choices=("CompactRow", "FullRow"),
            help="proof layout (CompactRow by default when a compact Rust entry point exists)")
  parser.add_argument("--protect", type=Path, action="append", default=[],
            help="additional read-only Lean definition used by a custom contract")
  parser.add_argument("--lean-mcp", action=argparse.BooleanOptionalAction, default=False,
            help="enable local Lean MCP proof-inspection tools for the agent (default: off)")
  parser.add_argument("--publish", action=argparse.BooleanOptionalAction, default=True,
            help="commit and push the verified query proof after a run (default: on)")
  checks = parser.add_mutually_exclusive_group()
  checks.add_argument("--check-only", action="store_true", help="build and audit an existing proof without Codex")
  checks.add_argument("--publish-only", action="store_true",
            help="verify and publish an existing proof without Codex")
  checks.add_argument("--prepare-only", action="store_true",
            help="install a missing extraction and check the solution contract without Codex")
  checks.add_argument("--check-sandbox", action="store_true", help="test actual Codex write permissions without an API call")
  args = parser.parse_args()
  if args.query < 1:
    parser.error("--query must be positive")
  if args.publish_only and not args.publish:
    parser.error("--publish-only and --no-publish cannot be used together")
  implementation = args.implementation
  query = args.query
  lean_module = f"VerifiedBespoke.Joblight.{METHODS[implementation]}.Q{query}"
  supports_compact = query in compact_entries(implementation)
  layout = args.input_layout or ("CompactRow" if supports_compact else "FullRow")
  if layout == "CompactRow" and not supports_compact:
    parser.error(f"no CompactRow entry point for {implementation} Q{query}")
  lean_module += f".{layout}"
  target = LEAN.joinpath(*lean_module.split("."))
  generated = target / "Generated.lean"
  proof = target / "Correctness.lean"
  if any(not path.is_file() for path in args.protect):
    parser.error("--protect requires an existing file")
  env = os.environ.copy()
  keys = [env.pop(name, "") for name in KEY_NAMES]
  install_missing = args.prepare_only and not generated.exists() and not generated.is_symlink()
  if not generated.is_file() and not install_missing:
    parser.error(f"missing extraction at {generated.relative_to(ROOT)}\n"
                 "Run this command with --prepare-only first.")
  if args.check_sandbox:
    protected = protected_files(target)
    protected.extend(path.resolve() for path in args.protect)
    return check_sandbox(target, list(dict.fromkeys(protected)), env)

  key = next((value.strip() for value in keys if value.strip()), "")
  mode = "codex"
  if args.prepare_only:
    mode = "prepare-only"
  elif args.check_only:
    mode = "check-only"
  elif args.publish_only:
    mode = "publish-only"
  publish = args.publish and mode in ("codex", "publish-only")
  lean_mcp = None
  if args.lean_mcp and mode == "codex":
    try:
      lean_mcp = lean_mcp_python(env)
    except (OSError, ValueError) as error:
      parser.error(str(error))
  env.setdefault("LEAN_NUM_THREADS", "4")

  start = time.monotonic()
  started_at = datetime.now(timezone.utc)
  results = ROOT / "results" / "proof-runs" / implementation / f"q{query}"
  if layout:
    results /= layout
  directory = create_run_directory(results, started_at)
  print(f"Run directory {directory}", flush=True)
  scratch = directory / "scratch"
  scratch.mkdir()
  timing_log = scratch / "lean-timings.jsonl"
  existed = proof.is_file()
  metrics = dict.fromkeys(USAGE_FIELDS, 0)
  metrics.update(usage_events=0, thread_id=None)
  report = {
    "implementation": implementation, "query": query, "model": MODEL,
    "reasoning_effort": EFFORT, "mode": mode, "contract_verified": False,
    "started_at_utc": started_at.isoformat(), "proof_existed_at_start": existed,
    "theorem": None, "extraction_verified": False, "proof_verified": False, "codex_exit_code": None,
    "extraction_seconds": None,
    "agent_seconds": None,
    "input_layout": layout,
    "lean_mcp": lean_mcp is not None,
    "publication": "not attempted" if publish else "disabled",
    "sandbox_verified": None, "codex_started": False,
  }
  exit_code = 1
  try:
    agent_env = (lean_timing.timed_environment(env, directory / "agent-bin", "agent", timing_log)
                 if mode == "codex" else None)
    env = lean_timing.timed_environment(env, directory / "launcher-bin", "launcher", timing_log)
    if install_missing:
      print(f"Extracting missing {generated.relative_to(ROOT)}", flush=True)
      command = [
        sys.executable, str(ROOT / "scripts/extraction/extract-joblight.py"), implementation,
        "--queries", str(query), "--input-layout", layout, "--if-missing",
      ]
      subprocess.run(command, cwd=ROOT, env=env, check=True)
    source = generated.read_text()
    namespace, entry = extracted_entry(source, implementation, query, layout)
    if PLACEHOLDER.search(source):
      raise ValueError("generated Lean must be free of proof placeholders")
    protected = protected_files(target)
    protected.extend(path.resolve() for path in args.protect)
    initial_branch = publication.branch(ROOT, env) if publish else None
    report["extraction_axioms"] = require_fresh_extraction(
      implementation, query, layout, directory, env, report
    )
    if generated.read_text() != source:
      raise RuntimeError("stored extraction changed during preflight")
    report["extraction_verified"] = True
    contract, solution = load_contract(
      target, query, implementation, lean_module, namespace, entry, source, protected
    )
    report["theorem"] = solution
    before = {path: path.read_bytes() for path in protected}
    prepare_contract(f"{lean_module}.Contract", contract, solution, directory, env)
    report["contract_verified"] = True
    if args.prepare_only:
      exit_code = 0
      return exit_code
    if mode == "codex":
      sandbox_log = directory / "sandbox-check.log"
      with sandbox_log.open("w") as log:
        report["sandbox_verified"] = check_sandbox(target, list(before), env,
                             scratch=scratch, log=log) == 0
      if not report["sandbox_verified"]:
        raise RuntimeError(f"sandbox preflight failed; Codex was not started. See {sandbox_log}")
      (target / "Auxs").mkdir(exist_ok=True)
      if not key:
        if not sys.stdin.isatty():
          raise RuntimeError("set CODEX_API_KEY or run from a terminal to enter your key")
        key = getpass.getpass("OpenAI API key for this run: ").strip()
        if not key:
          raise RuntimeError("an API key is required")
      permissions = proof_permissions(target, before, scratch)
      mcp_options = lean_mcp_options(lean_mcp, permissions, scratch) if lean_mcp else []
      report["codex_started"] = True
      prompt = proof_prompt(entry, query, implementation, layout, solution, proof, scratch, lean_module, contract)
      agent_started = time.monotonic()
      try:
        report["codex_exit_code"] = run_codex(
          prompt, key, agent_env, directory, metrics, permissions, mcp_options
        )
      finally:
        report["agent_seconds"] = time.monotonic() - agent_started
    changed = [str(path) for path, data in before.items()
         if not path.is_file() or path.read_bytes() != data]
    if changed:
      raise RuntimeError("protected proof inputs changed: " + ", ".join(changed))
    if proof.is_file():
      verified_sources = publication.proof_snapshot(target) if publish or mode == "codex" else {}
      # Import the trusted module once if the candidate already uses it
      # to state its solution. Its source was checked against the snapshot.
      audit_contract = f"import {lean_module}.Contract"
      report["axioms"] = verify(lean_module, audit_contract, solution, entry, directory, env)
      report["proof_verified"] = True
    else:
      raise RuntimeError(f"missing proof {proof.relative_to(ROOT)}")
    if report["codex_exit_code"] not in (None, 0):
      report["error"] = "Codex exited unsuccessfully"
    elif mode == "codex" and not metrics["usage_events"]:
      report["error"] = "Codex did not report token usage"
    else:
      summary_path = target / "ProofRunSummary.json"
      if mode == "codex" and summary_path not in before:
        summary_path = store_proof_summary(target, verified_sources, report, metrics, start, timing_log)
      if publish:
        if summary_path.is_file():
          summary_bytes = summary_path.read_bytes()
          stored = json.loads(summary_bytes)
          if (stored.get("proof_verified") and stored.get("theorem") == solution
              and stored.get("proof_source_sha256") == proof_source_digest(target, verified_sources)):
            verified_sources[summary_path] = summary_bytes
        generated_inputs = {
          path for path in (target / "Spec.lean", target / "Contract.lean")
          if path in before and before[path].startswith(contracts.CATALOG_HEADER.encode())
        }
        message = f"Prove JOB-light {implementation} Q{query} ({layout})"
        publication.publish(ROOT, LEAN, target, initial_branch, verified_sources, before,
                            generated_inputs, message, directory, env, report)
      exit_code = 0
  except KeyboardInterrupt:
    report["error"] = "interrupted"
    exit_code = 130
  except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
    report["error"] = str(error)
  finally:
    report.update(report_metrics(report, metrics, start, timing_log))
    (directory / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2), flush=True)
  return exit_code


if __name__ == "__main__":
  sys.exit(main())
