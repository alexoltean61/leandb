"""Check the staged proof contract against the demo's audited Lean."""
from importlib import import_module
import os
from pathlib import Path
import subprocess
import sys


def main():
  query = int(sys.argv[1])
  workspace = Path.cwd()
  sys.path.insert(0, str(workspace))
  launcher = import_module("scripts.proof.prove-joblight")
  module = f"VerifiedBespoke.Joblight.Optimized.Q{query}.CompactRow"
  target = workspace.joinpath("lean", *module.split("."))
  source = (target / "Generated.lean").read_text()
  if launcher.PLACEHOLDER.search(source):
    raise ValueError("Generated Lean must be free of proof placeholders.")
  namespace, entry = launcher.extracted_entry(source, "optimized", query, "CompactRow")
  contract, solution = launcher.load_contract(target, query, "optimized", module, namespace, entry,
                                             source, [])
  logs = workspace / "proof-setup"
  logs.mkdir(exist_ok=True)
  print("Checking Spec.lean and Contract.lean against Generated.lean…", flush=True)
  try:
    launcher.prepare_contract(f"{module}.Contract", contract, solution, logs, os.environ.copy())
  except RuntimeError as error:
    print(error, file=sys.stderr)
    return 1
  except subprocess.CalledProcessError:
    print((logs / "contract-check.log").read_text(errors="replace")[-4000:], file=sys.stderr)
    return 1
  return 0


if __name__ == "__main__":
  sys.exit(main())
