"""Time the Lake and Lean commands in a JOB-light proof run."""

import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time


NESTED = "JOBLIGHT_LEAN_TIMING_ACTIVE"


def timed_environment(env, directory, source, log, *, python=sys.executable):
  """Use run-local wrappers while preserving the original toolchain shims."""
  directory.mkdir()
  path = env.get("PATH", os.defpath)
  for tool in ("lake", "lean"):
    executable = shutil.which(tool, path=path)
    if executable is None:
      continue
    wrapper = directory / tool
    command = [python, str(Path(__file__).resolve()), source, str(log), tool, executable]
    wrapper.write_text(f'#!/bin/sh\nexec {shlex.join(command)} "$@"\n')
    wrapper.chmod(0o755)
  return {**env, "PATH": os.pathsep.join((str(directory), path))}


def run(source, log, tool, executable, *args):
  command = [executable, *args]
  env = {**os.environ, NESTED: "1"}
  server = "--server" in args or (tool == "lake" and "serve" in args)
  # Lake can invoke Lean through PATH. Charge the outer invocation once.
  if NESTED in os.environ or server:
    os.execve(executable, command, env)

  if tool == "lake" and "build" in args:
    kind = "build"
  elif tool == "lean" or args[:2] == ("env", "lean"):
    kind = "check"
  else:
    kind = "lake_other"
  start = time.monotonic()
  code = None
  try:
    code = subprocess.run(command, env=env, check=False).returncode
  finally:
    record = {
      "source": source, "kind": kind, "command": [tool, *args],
      "elapsed_seconds": time.monotonic() - start, "exit_code": code,
    }
    data = (json.dumps(record) + "\n").encode()
    with open(log, "ab", buffering=0) as output:
      output.write(data)
  return code if code >= 0 else 128 - code


def summarize(log):
  totals = {}
  for source in ("launcher", "agent"):
    totals[source] = {
      "commands": 0, "elapsed_seconds": 0.0, "build_seconds": 0.0,
      "check_seconds": 0.0, "lake_other_seconds": 0.0,
    }
  if log.is_file():
    for line in log.read_text().splitlines():
      record = json.loads(line)
      total = totals[record["source"]]
      total["commands"] += 1
      total["elapsed_seconds"] += record["elapsed_seconds"]
      total[f'{record["kind"]}_seconds'] += record["elapsed_seconds"]
  total_seconds = round(sum(total["elapsed_seconds"] for total in totals.values()), 3)
  for total in totals.values():
    for field in total.keys() - {"commands"}:
      total[field] = round(total[field], 3)
  return {"total_seconds": total_seconds, **totals}


if __name__ == "__main__":
  sys.exit(run(*sys.argv[1:]))
