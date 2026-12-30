"""Filesystem visible to one JOB-light proof attempt."""
import fcntl
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

from scripts.misc.joblight_targets import ROOT

LEAN = ROOT / "lean"


def trusted_sources(target, extra):
  """Follow local contract imports, rejecting dependencies on other solutions."""
  allowed = {target / name for name in (
    "Generated.lean", "Contract.lean", "Spec.lean", "Auxs/Spec.lean"
  )}
  nested = LEAN / "VerifiedBespoke/Joblight/NestedLoop"
  if target == nested / "Q1/FullRow":
    # The legacy contract imports an index of all nine NestedLoop extractions.
    allowed.update(nested / f"Q{n}/FullRow/Generated.lean" for n in range(2, 10))
  pending = [target / "Generated.lean", target / "Contract.lean", *extra]
  sources = set()
  while pending:
    path = pending.pop()
    if path in sources:
      continue
    if path.resolve() != path or not path.is_relative_to(LEAN / "VerifiedBespoke"):
      raise ValueError(f"expected a local Lean source: {path}")
    if path.suffix != ".lean" or not path.is_file():
      raise ValueError(f"missing Lean input: {path}")
    if re.search(r"/Q\d+/", path.as_posix()) and path not in allowed:
      raise ValueError(f"contract isolation excludes {path}")
    sources.add(path)
    for module in re.findall(r"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+(VerifiedBespoke[.\w]*)", path.read_text()):
      pending.append(LEAN.joinpath(*module.split(".")).with_suffix(".lean"))
  return sources


class Workspace:
  def __init__(self, target, directory, extra, mcp):
    self.target = target
    self.directory = directory
    self.inputs = trusted_sources(target, extra)
    self.candidate = directory / "candidate"
    self.candidate.mkdir()
    (self.candidate / "Correctness.lean").touch()
    (self.candidate / "Auxs").mkdir()
    self.scratch = directory / "scratch"
    self.scratch.mkdir(exist_ok=True)
    self.tools = directory / "agent-bin"
    self.toolchain = Path(subprocess.check_output(
      ["elan", "which", "lake"], cwd=LEAN, text=True).strip()).parent.parent
    self.mcp = mcp

  def environment(self, *, audit=False):
    tools = self.directory / "audit-bin" if audit else self.tools
    return {
      "HOME": "/home/prover", "LANG": "C.UTF-8", "TMPDIR": "/tmp",
      "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "4"),
      "PATH": f"{tools}:/tools:{self.toolchain}/bin:/usr/bin:/bin",
    }

  def command(self, *, audit=False):
    """Use an empty root. Only the Codex client needs host networking."""
    args = ["bwrap", "--die-with-parent", "--unshare-pid", "--unshare-ipc",
            "--unshare-uts", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
            "--tmpfs", "/home/prover", "--chdir", str(LEAN if audit else ROOT)]
    if audit:
      args.append("--unshare-net")

    def mount(source, destination=None, *, writable=False):
      args.extend(["--bind" if writable else "--ro-bind", str(source), str(destination or source)])

    for path in ("/usr", "/bin", "/lib", "/lib64", "/etc/ssl", "/etc/resolv.conf",
                 "/etc/hosts", "/etc/nsswitch.conf", "/etc/passwd", "/etc/group",
                 "/etc/ld.so.cache", "/etc/gitconfig"):
      if Path(path).exists():
        mount(path)
    mount(self.toolchain)
    mount(LEAN / ".lake/packages")
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
      mount(LEAN / name)
    for name in ("build", "config"):
      private = self.directory / ("audit" if audit else "agent") / name
      private.mkdir(parents=True, exist_ok=True)
      mount(private, LEAN / ".lake" / name, writable=True)
    for name in ("Correctness.lean", "Auxs"):
      mount(self.candidate / name, self.target / name, writable=not audit)
    for path in sorted(self.inputs):
      mount(path)
    mount(ROOT / "scripts/time/joblight-lean-timing.py")
    if audit:
      mount(self.directory / "Audit.lean")
      mount(self.directory / "audit-bin")
      mount(self.directory / "audit-timings.jsonl", writable=True)
    else:
      mount(ROOT / "AGENTS.md")
      mount(LEAN / "VerifiedBespoke/Basic.lean")
      mount(self.scratch, writable=True)
      mount(self.tools)
      codex = shutil.which("codex")
      if not codex:
        raise ValueError("codex is required for proof attempts")
      binary = Path(codex).resolve()
      mount(binary, "/tools/codex")
      for name in ("codex-exec-server", "codex-code-mode-host"):
        sibling = binary.with_name(name)
        if sibling.exists():
          mount(sibling, f"/tools/{name}")
      if shutil.which("rg"):
        mount(shutil.which("rg"), "/tools/rg")
      if self.mcp:
        mount(ROOT / "scripts/proof/lean-proof-mcp.py")
        python = Path(self.mcp[0])
        if python.is_relative_to("/nix/store"):
          closure = subprocess.check_output(
            ["nix-store", "--query", "--requisites", str(Path(*python.parts[:4]))], text=True)
          for package in closure.splitlines():
            mount(package)
        elif not python.is_relative_to("/usr"):
          venv = python.parent.parent
          if not (venv / "pyvenv.cfg").is_file() or ROOT.is_relative_to(venv):
            raise ValueError("use a dedicated Python virtual environment for Lean MCP")
          mount(venv)
    return [*args, "--remount-ro", "/", "--"]

  def sources(self):
    """Only regular Lean files may cross from the agent into the checkout."""
    files = [self.candidate / "Correctness.lean"]
    for path in (self.candidate / "Auxs").rglob("*"):
      if path.is_symlink() or not (path.is_dir() or path.is_file()):
        raise ValueError(f"invalid candidate file: {path}")
      if path.is_file() and path.suffix == ".lean":
        # A bind mount may have left an empty file under the legacy Auxs/Spec.
        if self.target / path.relative_to(self.candidate) not in self.inputs:
          files.append(path)
    if not files[0].stat().st_size:
      raise ValueError("agent produced no Correctness.lean")
    return {path.relative_to(self.candidate): path.read_bytes() for path in files}

  def install(self, sources):
    """Archive the active proof and replace verified files under a per-query lock."""
    previous = self.directory / "previous"
    lock_path = self.directory.parent / "install.lock"
    with lock_path.open("a") as lock, tempfile.TemporaryDirectory(dir=self.target) as temp:
      fcntl.flock(lock, fcntl.LOCK_EX)
      staged = Path(temp)
      for relative, data in sources.items():
        path = self.target / relative
        if not path.is_relative_to(self.target) or path.resolve() != path or path in self.inputs:
          raise ValueError(f"invalid proof destination: {path}")
        (staged / relative).parent.mkdir(parents=True, exist_ok=True)
        (staged / relative).write_bytes(data)

      # Preserve the complete old proof, including helpers the new proof omits.
      old = [self.target / "Correctness.lean", self.target / "ProofRunSummary.json"]
      old.extend((self.target / "Auxs").rglob("*.lean"))
      obsolete = []
      for path in old:
        if path.is_symlink():
          raise ValueError(f"unexpected proof symlink: {path}")
        if path.is_file() and path not in self.inputs:
          relative = path.relative_to(self.target)
          if relative not in sources and relative.parts[0] == "Auxs":
            obsolete.append(relative)
          backup = previous / relative
          backup.parent.mkdir(parents=True, exist_ok=True)
          shutil.copy2(path, backup)

      changed = []
      try:
        for relative in obsolete:
          (self.target / relative).unlink()
          changed.append(relative)
        for relative in sorted(sources):
          path = self.target / relative
          path.parent.mkdir(parents=True, exist_ok=True)
          (staged / relative).replace(path)
          changed.append(relative)
      except (OSError, KeyboardInterrupt):
        for relative in reversed(changed):
          path = self.target / relative
          backup = previous / relative
          if backup.exists():
            (staged / relative).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(backup, staged / relative)
            (staged / relative).replace(path)
          else:
            path.unlink()
        raise
