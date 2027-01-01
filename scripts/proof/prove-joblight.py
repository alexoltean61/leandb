#!/usr/bin/env python3
"""Run and measure a Codex proof attempt for an extracted JOB-light query."""
import argparse
from datetime import datetime, timezone
import fcntl
import getpass
import hashlib
from importlib import import_module
import json
import math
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
Workspace = import_module("scripts.proof.manage-proof-workspace").Workspace

LEAN = ROOT / "lean"
MODEL = "gpt-6.2-sol"
EFFORT = "medium"
DEFAULT_FOUNDRY_URL = "https://data-systems-codex.services.ai.azure.com/openai/v1"
# Standard short-context USD per million tokens. The CLI reports turn totals.
PRICES = {"input": 2.0, "cached_input": 0.10, "cache_write_input": 2.50, "output": 10.0}
PRICING_URL = "https://developers.openai.com/api/docs/models/gpt-6.2-sol"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PLACEHOLDER = re.compile(
  r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe)[ \t]+)*(?:axiom|opaque)\b"
  r"|\b(?:sorry|admit)\b")
USAGE_FIELDS = ("input_tokens", "cached_input_tokens", "output_tokens",
        "reasoning_output_tokens", "cache_write_input_tokens")
KEY_NAMES = ("CODEX_API_KEY", "OPENAI_API_KEY", "FOUNDRY_API_KEY")
LEAN_MCP_TOOLS = (
  "lean_goal", "lean_term_goal", "lean_diagnostic_messages", "lean_hover_info",
  "lean_file_outline", "lean_local_search", "lean_declaration_file",
)


def extracted_entry(source, implementation, query, layout):
  if implementation == "demo":
    if (len(re.findall(r"(?m)^namespace DemoQuery$", source)) != 1
        or len(re.findall(r"(?m)^def run(?=[ \t\n])", source)) != 1):
      raise ValueError(f"cannot identify DemoQuery.run for JOB-light Q{query}")
    return "DemoQuery", "DemoQuery.run"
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


def validate_catalog_sources(target, query, implementation, lean_module, namespace, entry, source):
  """Check that stored catalog inputs still match the SQL and extracted entry point."""
  sql = ROOT / contracts.SQL_SOURCE
  statements = [line.strip() for line in sql.read_text().splitlines() if line.strip()]
  if query > len(statements):
    raise ValueError(f"no SQL statement for Q{query} in {contracts.SQL_SOURCE}")
  spec_file, contract_file = target / "Spec.lean", target / "Contract.lean"
  statement = statements[query - 1]
  inputs = [sql]
  if implementation == "demo":
    schema = ROOT / "joblight-columns.json"
    inputs.append(schema)
    render = (contracts.render_demo_compact_catalog if lean_module.endswith(".CompactRow")
              else contracts.render_generic_catalog)
    spec, contract = render(query, lean_module, statement, source, json.loads(schema.read_text()))
  else:
    render = (contracts.render_compact_catalog if lean_module.endswith(".CompactRow")
              else contracts.render_catalog)
    spec, contract = render(query, implementation, lean_module, namespace, entry, statement, source)
  outputs = {spec_file: spec, contract_file: contract}
  for path, expected in outputs.items():
    if path.read_text() != expected:
      raise ValueError(f"{path.relative_to(ROOT)} differs from generated SQL input. "
              "Review it before replacing it.")
  return inputs


# The outer bwrap mount table enforces all filesystem restrictions.
# A second user namespace is unavailable under Ubuntu's bwrap AppArmor profile.
PROOF_PERMISSIONS = [
  "-c", 'approval_policy="never"',
  "-c", 'default_permissions="joblight-proof"',
  "-c", 'permissions.joblight-proof.filesystem={":root"="write"}',
  "-c", 'permissions.joblight-proof.network.enabled=false',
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
from pathlib import Path
import socket
import sys

try:
  socket.socket()
except PermissionError:
  pass
else:
  raise SystemExit("unexpected network access")

target, scratch, hidden, *inputs = map(Path, sys.argv[1:])
for path in inputs:
  with path.open("rb") as source:
    source.read(1)
  try:
    path.open("ab").close()
  except OSError as error:
    if error.errno not in (errno.EROFS, errno.EPERM, errno.EACCES):
      raise
  else:
    raise SystemExit(f"unexpected write access to {path}")
proof = target / "Correctness.lean"
if proof.read_bytes():
  raise SystemExit("existing proof visible")
proof.write_text("-- probe")
proof.write_text("")
for directory in (target / "Auxs", scratch, Path("lean/.lake/build"), Path("lean/.lake/config"), Path("/tmp")):
  probe = directory / "write-probe"
  probe.write_text("test")
  probe.unlink()
for entry in Path("lean/VerifiedBespoke/Joblight").rglob("Correctness.lean"):
  if entry.resolve() != proof:
    raise SystemExit(f"unexpected proof visible: {entry}")
for path in (hidden, Path(".git"), Path("lean/Main.lean"), Path("lean/.lake/build/lib"),
             target / "ProofRunSummary.json"):
  if path.exists():
    raise SystemExit(f"unexpected read access to {path}")
print("Verified proof writes, read-only inputs and hidden prior work.")
"""


def check_sandbox(workspace, log=None):
  # The host path is hidden even though its contents are mounted at the target.
  hidden = workspace.candidate / "Correctness.lean"
  command = [
    *workspace.command(), "codex", "sandbox", *PROOF_PERMISSIONS,
    "--permission-profile", "joblight-proof", "--cd", str(ROOT),
    "--", "/usr/bin/python3", "-c", SANDBOX_PROBE,
    str(workspace.target), str(workspace.scratch), str(hidden),
    str(LEAN / "VerifiedBespoke/Basic.lean"), *map(str, sorted(workspace.inputs)),
  ]
  return subprocess.run(command, env=workspace.environment(), stdout=log,
                        stderr=subprocess.STDOUT if log else None).returncode


def cost(usage, rates):
  cached = usage["cached_input_tokens"]
  written = usage["cache_write_input_tokens"]
  uncached = max(0, usage["input_tokens"] - cached - written)
  return round((uncached * rates["input"] + cached * rates["cached_input"]
         + written * rates["cache_write_input"]
         + usage["output_tokens"] * rates["output"]) / 1_000_000, 10)


def report_metrics(report, metrics, start, timing_log):
  usage = metrics["usage_events"]
  rates = report["pricing_usd_per_million"]
  no_usage = None if report["codex_started"] else 0
  totals = metrics if usage else {**metrics, **dict.fromkeys(USAGE_FIELDS, no_usage)}
  return {
    **totals,
    "elapsed_seconds": round(time.monotonic() - start, 3),
    "lean_timing": lean_timing.summarize(timing_log),
    "estimated_cost_usd": (cost(metrics, rates) if rates else None) if usage else no_usage,
    "cost_basis": "Standard short-context text-token estimate using reported usage",
    "pricing_url": PRICING_URL if report["model"] == MODEL and rates == PRICES else None,
  }


def proof_source_digest(target, sources):
  hashes = {path.relative_to(target).as_posix(): hashlib.sha256(contents).hexdigest()
            for path, contents in sources.items()}
  return hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()


def store_proof_summary(target, sources, report, metrics, start, timing_log):
  summary = {**report, **report_metrics(report, metrics, start, timing_log),
             "proof_source_sha256": proof_source_digest(target, sources),
             "proof_files": sorted(path.relative_to(target).as_posix() for path in sources)}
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
    *(flag for name in KEY_NAMES for flag in ("-u", name)),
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


def provider_options(provider, foundry_url):
  if provider == "openai":
    return ["-c", 'model_provider="openai"']
  return [
    "--web-search", "disabled",
    "-c", 'model_provider="foundry"',
    "-c", 'model_providers.foundry.name="Azure AI Foundry"',
    "-c", f"model_providers.foundry.base_url={json.dumps(foundry_url)}",
    "-c", 'model_providers.foundry.env_key="FOUNDRY_API_KEY"',
    "-c", 'model_providers.foundry.wire_api="responses"',
    "-c", "model_providers.foundry.supports_websockets=false",
  ]


def run_codex(prompt, key, key_name, env, directory, metrics, permissions, options, mcp_options, workspace,
              usage_log=None, model=MODEL, effort=EFFORT):
  command = [
    *workspace.command(), "codex", "exec", "--skip-git-repo-check", "--json", "--ephemeral", "--ignore-user-config",
    "--model", model, *permissions, *options, *mcp_options,
    "--effort", effort,
    "-c", 'shell_environment_policy.filters={CODEX_API_KEY="exclude", OPENAI_API_KEY="exclude", FOUNDRY_API_KEY="exclude"}',
    "-c", f'shell_environment_policy.set.PATH={json.dumps(env["PATH"])}',
    "--cd", str(ROOT), "-",
  ]
  with (directory / "events.jsonl").open("w", buffering=1) as events, (
    directory / "codex.log"
  ).open("w", buffering=1) as log, tempfile.TemporaryFile(mode="w+") as prompt_file:
    prompt_file.write(prompt)
    prompt_file.seek(0)
    process = subprocess.Popen(
      command, cwd=ROOT, env={**env, key_name: key},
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
            if usage_log:
              with usage_log.open("a", encoding="utf-8") as stream:
                stream.write(json.dumps({name: usage.get(name, 0) for name in USAGE_FIELDS}) + "\n")
              print("Model usage reported.", flush=True)
        elif kind == "thread.started":
          metrics["thread_id"] = event.get("thread_id")
        elif kind in ("error", "turn.failed"):
          if kind == "turn.failed":
            error = event.get("error")
            message = error.get("message") if isinstance(error, dict) else error
            if isinstance(message, str) and message.strip():
              metrics["agent_error"] = message.strip()[:1000]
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


def build_lean(module, log, env, prefix=()):
  lake_dir = LEAN / ".lake"
  lake_dir.mkdir(exist_ok=True)
  with (lake_dir / "proof-launcher-build.lock").open("a") as lock, log.open("w") as output:
    fcntl.flock(lock, fcntl.LOCK_EX)
    result = subprocess.run([*prefix, "lake", "build", module], cwd=LEAN, env=env,
                            stdout=output, stderr=subprocess.STDOUT, check=False)
  if result.returncode:
    lines = log.read_text(errors="replace").splitlines()
    diagnostics = [line[:400] for line in lines if line.startswith("error:")][:3]
    raise RuntimeError("\n".join([f"Lean build failed for {module}.", *diagnostics, f"Log: {log}"]))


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


def load_contract(target, query, implementation, lean_module, namespace, entry, source, protected):
  contract_file = target / "Contract.lean"
  spec_file = target / "Spec.lean"
  header = (contracts.COMPACT_CATALOG_HEADER if lean_module.endswith(".CompactRow")
            else contracts.CATALOG_HEADER)
  contract = contract_file.read_text()
  if implementation == "demo" or contract.startswith(header) or spec_file.read_text().startswith(header):
    inputs = validate_catalog_sources(target, query, implementation, lean_module, namespace, entry, source)
    protected.extend((*inputs, spec_file, contract_file))
  names = re.findall(r"(?m)^-- Proof solution: ([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+)[ \t]*$", contract)
  if len(names) != 1:
    raise ValueError(f"{contract_file} must have one '-- Proof solution: <qualified name>' line")
  if PLACEHOLDER.search(contract):
    raise ValueError("the contract must be free of proof placeholders")
  return contract, names[0]


class MissingLeanDeclaration(RuntimeError):
  def __init__(self, name, log):
    super().__init__(f"Missing expected Lean declaration `{name}`. See {log}")
    self.name = name


def audit_axioms(audit, names, log, env, prefix=()):
  result = subprocess.run([*prefix, "lake", "env", "lean", str(audit)], cwd=LEAN, env=env,
                          capture_output=True, text=True, check=False)
  output = result.stdout + result.stderr
  log.write_text(output)
  if result.returncode != 0:
    missing = next((name for name in names if f"Unknown constant `{name}`" in output
                    or f"Unknown identifier `{name}`" in output), None)
    if missing:
      raise MissingLeanDeclaration(missing, log)
    diagnostic = re.search(r"(?m)^.*?:\d+:\d+: error(?:\([^\n]*?\))?: ([^\n]+)", output)
    detail = f" {diagnostic[1]}" if diagnostic else ""
    raise RuntimeError(f"Lean axiom check failed.{detail} See {log}")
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


def audit_stored_extraction(lean_module, entry, directory, env):
  generated_module = f"{lean_module}.Generated"
  print(f"Building and checking axioms for {generated_module}", flush=True)
  build_lean(generated_module, directory / "generated-build.log", env)
  audit = directory / "ExtractionAudit.lean"
  audit.write_text(f"import {generated_module}\n#print axioms {entry}\n")
  return audit_axioms(audit, (entry,), directory / "extraction-axioms.log", env)


def counterexample_name(solution, query):
  return f"{solution.rsplit('.', 1)[0]}.q{query}_no_solution_with_expected_hyp"


def verify(lean_module, contract, solution, entry, directory, env, workspace=None, *, counterexample):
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
  prefix = []
  if workspace:
    audit_log = directory / "audit-timings.jsonl"
    audit_log.touch()
    env = lean_timing.timed_environment(
      workspace.environment(audit=True), directory / "audit-bin", "launcher",
      audit_log, python="/usr/bin/python3")
    prefix = workspace.command(audit=True)
  try:
    build_lean(f"{lean_module}.Correctness", directory / "lean-build.log", env, prefix)
    try:
      return audit_axioms(audit, (entry, solution), directory / "axioms.log", env, prefix)
    except MissingLeanDeclaration as missing:
      if missing.name != solution:
        raise
      audit.write_text(
        f"import {lean_module}.Correctness\n{contract}\n"
        f"open scoped {solution.rsplit('.', 1)[0]}\n"
        "private theorem checkedRefutation :\n"
        f"    ¬ ∃ solution : {namespace}.ExpectedSolution,\n"
        f"      solution.1 = {namespace}.expectedHyp :=\n"
        f"  {counterexample}\n"
        f"#print axioms {entry}\n#print axioms {counterexample}\n"
      )
      try:
        return audit_axioms(audit, (entry, counterexample), directory / "counterexample-axioms.log", env, prefix)
      except MissingLeanDeclaration as absent:
        if absent.name != counterexample:
          raise
        raise missing from None
  finally:
    if workspace:
      with (directory / "scratch/lean-timings.jsonl").open("ab") as output:
        output.write(audit_log.read_bytes())


def proof_prompt(entry, query, implementation, layout, solution, proof, scratch, lean_module, contract):
  namespace = contract_namespace(solution)
  if implementation == "demo" and layout == "FullRow":
    inputs = ("Use the fixed generic row abstraction and SQL specification from Spec.lean. "
              "The contract's checkedRun calls DemoQuery.run and rejects malformed output rows. "
              "Show that each returned row has the required arity and contains integer ID cells.")
  elif layout == "CompactRow":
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
Run `lake build {lean_module}.Correctness` from lean/ and audit the entry point and solution.
If you find a counterexample, define the witness database and prove it meets the
fixed hypothesis. In the same namespace as the requested solution, export
`{counterexample_name(solution, query)}` with this type:
`¬ ∃ solution : {namespace}.ExpectedSolution, solution.hyp = {namespace}.expectedHyp`.
If blocked, report the precise remaining Lean goals.

Trusted Lean check (the launcher imports {lean_module}.Correctness):
{contract}
"""


def main():
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("--implementation", required=True, choices=(*METHODS, "demo"))
  parser.add_argument("--query", type=int, default=1)
  parser.add_argument("--model", default=MODEL, help="model to run for a live proof attempt")
  parser.add_argument("--effort", choices=("low", "medium", "high", "xhigh", "max", "ultra", "persistent"), default=EFFORT,
            help="reasoning effort for a live proof attempt")
  parser.add_argument("--pricing-json", help="estimated USD per million tokens as a JSON object")
  parser.add_argument("--provider", choices=("azure", "openai"), help="required for live proof attempts")
  parser.add_argument("--foundry-url", help="override the Azure AI Foundry endpoint")
  parser.add_argument("--usage-log", type=Path, help="append reported token usage as JSON lines")
  parser.add_argument("--input-layout", choices=("CompactRow", "FullRow"),
            help="proof layout (CompactRow by default when a compact Rust entry point exists)")
  parser.add_argument("--protect", type=Path, action="append", default=[],
            help="additional read-only Lean definition used by a custom contract")
  parser.add_argument("--lean-mcp", action=argparse.BooleanOptionalAction, default=False,
            help="enable local Lean MCP proof-inspection tools for the agent (default: off)")
  parser.add_argument("--publish", action=argparse.BooleanOptionalAction, default=True,
            help="commit and push the verified query proof after a run (default: on)")
  checks = parser.add_mutually_exclusive_group()
  checks.add_argument("--check-only", action="store_true", help="build and check an existing proof without Codex")
  checks.add_argument("--publish-only", action="store_true",
            help="verify and publish an existing proof without Codex")
  checks.add_argument("--prepare-only", action="store_true",
            help="check the stored extraction and solution contract without Codex")
  checks.add_argument("--check-sandbox", action="store_true", help="test proof isolation without an API call")
  args = parser.parse_args()
  rates = PRICES if args.model == MODEL else None
  if args.pricing_json is not None:
    try:
      rates = json.loads(args.pricing_json)
    except json.JSONDecodeError:
      parser.error("--pricing-json must be a JSON object with pricing rates")
    if (not isinstance(rates, dict) or rates.keys() != PRICES.keys()
        or any(type(rate) not in (int, float) or not math.isfinite(rate) or rate < 0 for rate in rates.values())):
      parser.error("--pricing-json must provide nonnegative input, cached_input, cache_write_input, and output rates")
  if args.query < 1:
    parser.error("--query must be positive")
  if args.publish_only and not args.publish:
    parser.error("--publish-only and --no-publish cannot be used together")
  if args.publish_only and args.implementation == "demo":
    parser.error("demo proofs are stored in the session workspace")
  offline = args.prepare_only or args.check_only or args.publish_only or args.check_sandbox
  if not offline and args.provider is None:
    parser.error("live proof attempts require --provider azure or --provider openai")
  if args.foundry_url is not None and (args.provider != "azure" or not args.foundry_url.startswith("https://")):
    parser.error("--foundry-url requires --provider azure and an HTTPS endpoint")
  implementation = args.implementation
  query = args.query
  folder = "Demo" if implementation == "demo" else METHODS[implementation]
  lean_module = f"VerifiedBespoke.Joblight.{folder}.Q{query}"
  supports_compact = implementation == "demo" or query in compact_entries(implementation)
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
  keys = {name: env.pop(name, "").strip() for name in KEY_NAMES}
  missing = [path for path in (generated, target / "Spec.lean", target / "Contract.lean")
             if not path.is_file()]
  if missing:
    message = "missing proof inputs:\n" + "\n".join(f"  {path.relative_to(ROOT)}" for path in missing)
    if generated in missing and implementation != "demo":
      message += ("\nTo create Generated.lean, run:\n"
                  f"  python3 scripts/extraction/extract-joblight.py {implementation} "
                  f"--queries {query} --input-layout {layout} --if-missing")
    parser.error(message)
  extra = [path.resolve() for path in args.protect]
  if args.check_sandbox:
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    try:
      with tempfile.TemporaryDirectory(prefix="sandbox-check-", dir=results) as temp:
        interpreter = lean_mcp_python(env) if args.lean_mcp else None
        workspace = Workspace(target, Path(temp), extra, interpreter)
        workspace.tools.mkdir()
        return check_sandbox(workspace)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
      parser.error(str(error))

  key_name = "FOUNDRY_API_KEY" if args.provider == "azure" else "CODEX_API_KEY"
  key = keys[key_name]
  if args.provider == "openai" and not key:
    key = keys["OPENAI_API_KEY"]
  mode = "codex"
  if args.prepare_only:
    mode = "prepare-only"
  elif args.check_only:
    mode = "check-only"
  elif args.publish_only:
    mode = "publish-only"
  publish = args.publish and implementation != "demo" and mode in ("codex", "publish-only")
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
    "implementation": implementation, "query": query, "model": args.model, "provider": args.provider,
    "pricing_usd_per_million": rates,
    "reasoning_effort": args.effort, "mode": mode, "contract_verified": False,
    "started_at_utc": started_at.isoformat(), "proof_existed_at_start": existed,
    "theorem": None, "extraction_verified": False, "proof_verified": False, "codex_exit_code": None,
    "counterexample_verified": False,
    "extraction_mode": "stored-lean-audit", "extraction_seconds": None,
    "agent_seconds": None,
    "input_layout": layout,
    "lean_mcp": lean_mcp is not None,
    "publication": "not attempted" if publish else "disabled",
    "sandbox_verified": None, "codex_started": False,
  }
  exit_code = 1
  try:
    workspace = None
    env = lean_timing.timed_environment(env, directory / "launcher-bin", "launcher", timing_log)
    source = generated.read_text()
    namespace, entry = extracted_entry(source, implementation, query, layout)
    if PLACEHOLDER.search(source):
      raise ValueError("generated Lean must be free of proof placeholders")
    protected = protected_files(target)
    protected.extend(path.resolve() for path in args.protect)
    initial_branch = publication.branch(ROOT, env) if publish else None
    report["extraction_axioms"] = audit_stored_extraction(lean_module, entry, directory, env)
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
      workspace = Workspace(target, directory, extra, lean_mcp)
      agent_env = lean_timing.timed_environment(
        workspace.environment(), workspace.tools, "agent", timing_log, python="/usr/bin/python3")
      report["candidate"] = str(workspace.candidate.relative_to(ROOT))
      sandbox_log = directory / "sandbox-check.log"
      with sandbox_log.open("w") as log:
        report["sandbox_verified"] = check_sandbox(workspace, log) == 0
      if not report["sandbox_verified"]:
        raise RuntimeError(f"sandbox preflight failed; Codex was not started. See {sandbox_log}")
      if not key:
        if not sys.stdin.isatty():
          raise RuntimeError(f"set {key_name} or run from a terminal to enter your key")
        provider_name = "Azure AI Foundry" if args.provider == "azure" else "OpenAI"
        key = getpass.getpass(f"{provider_name} API key for this run: ").strip()
        if not key:
          raise RuntimeError("an API key is required")
      permissions = PROOF_PERMISSIONS
      options = provider_options(args.provider, (args.foundry_url or DEFAULT_FOUNDRY_URL).rstrip("/"))
      mcp_options = lean_mcp_options(lean_mcp, permissions, scratch) if lean_mcp else []
      report["codex_started"] = True
      prompt = proof_prompt(entry, query, implementation, layout, solution, proof, scratch, lean_module, contract)
      agent_started = time.monotonic()
      try:
        report["codex_exit_code"] = run_codex(
          prompt, key, key_name, agent_env, directory, metrics, permissions, options, mcp_options, workspace,
          args.usage_log, args.model, args.effort
        )
      finally:
        report["agent_seconds"] = time.monotonic() - agent_started
    changed = [str(path) for path, data in before.items()
         if not path.is_file() or path.read_bytes() != data]
    if changed:
      raise RuntimeError("protected proof inputs changed: " + ", ".join(changed))
    if workspace:
      sources = workspace.sources()
      verified_sources = {target / path: data for path, data in sources.items()}
    elif proof.is_file():
      verified_sources = publication.proof_snapshot(target) if publish else {}
    else:
      raise RuntimeError(f"missing proof {proof.relative_to(ROOT)}")
    audit_contract = f"import {lean_module}.Contract"
    counterexample = counterexample_name(solution, query)
    report["axioms"] = verify(lean_module, audit_contract, solution, entry, directory, env, workspace,
                              counterexample=counterexample)
    if counterexample in report["axioms"]:
      report["counterexample_verified"] = True
      report["counterexample_theorem"] = counterexample
      print(f"Lean verified counterexample: {counterexample}", flush=True)
      return exit_code
    report["proof_verified"] = True
    if report["codex_exit_code"] not in (None, 0):
      report["error"] = metrics.get("agent_error", "Codex exited unsuccessfully")
    elif mode == "codex" and not metrics["usage_events"]:
      report["error"] = "Codex did not report token usage"
    else:
      summary_path = target / "ProofRunSummary.json"
      if workspace:
        report["retired_helpers"] = sorted(
          path.relative_to(target).as_posix() for path in (target / "Auxs").rglob("*.lean")
          if path.is_file() and path not in workspace.inputs and path not in verified_sources
        )
        candidate_sources = {workspace.candidate / path: data for path, data in sources.items()}
        summary = store_proof_summary(
          workspace.candidate, candidate_sources, report, metrics, start, timing_log)
        workspace.install({**sources, Path(summary.name): summary.read_bytes()})
        print(f"Installed verified proof in {target}", flush=True)
      if publish:
        if summary_path.is_file():
          summary_bytes = summary_path.read_bytes()
          stored = json.loads(summary_bytes)
          if "proof_files" in stored:
            files = {target / name for name in stored["proof_files"]}
            verified_sources = {path: data for path, data in verified_sources.items() if path in files}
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
    if report["codex_exit_code"] and (agent_error := metrics.get("agent_error")):
      report["error"] = f"Codex: {agent_error}\n{error}"
  finally:
    for name in ("agent", "audit"):
      shutil.rmtree(directory / name, ignore_errors=True)
    report.update(report_metrics(report, metrics, start, timing_log))
    (directory / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2), flush=True)
  return exit_code


if __name__ == "__main__":
  sys.exit(main())
