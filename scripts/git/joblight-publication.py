"""Publish the files that belong to a verified JOB-light proof."""

import fcntl
import json
import os
from pathlib import Path
import subprocess


def git(root, env, *args, log=None):
  result = subprocess.run(["git", *args], cwd=root, env=env,
                          capture_output=True, text=True, check=False)
  if log:
    with log.open("a") as output:
      output.write(result.stdout + result.stderr)
  if result.returncode:
    diagnostic = f"see {log}" if log else result.stderr.strip()
    raise RuntimeError(f"git {args[0]} failed ({result.returncode}); {diagnostic}")
  return result.stdout


def branch(root, env):
  return git(root, env, "rev-parse", "--symbolic-full-name", "HEAD").strip()


def proof_snapshot(target):
  files = [target / "Correctness.lean", *(target / "Auxs").rglob("*.lean")]
  return {path: path.read_bytes() for path in files if path.is_file()}


def proof_dependencies(lean, target, env):
  """Find the local helpers imported by Correctness and its helpers."""
  sources = set()
  imports = set()
  pending = [target / "Correctness.lean"]
  while pending:
    path = pending.pop()
    if path in sources:
      continue
    sources.add(path)
    result = subprocess.run(["lake", "env", "lean", "--src-deps", str(path)],
                            cwd=lean, env=env, capture_output=True, text=True, check=True)
    for line in result.stdout.splitlines():
      dependency = Path(line).resolve()
      if dependency.is_relative_to(target / "Auxs"):
        pending.append(dependency)
      elif dependency.is_relative_to(lean / "VerifiedBespoke"):
        imports.add(dependency)
  return sources, imports


def dirty_paths(root, env, paths):
  relative = sorted(str(path.relative_to(root)) for path in paths)
  if not relative:
    return set()
  tracked = git(root, env, "diff", "--name-only", "--no-renames", "-z", "HEAD", "--", *relative)
  untracked = git(root, env, "ls-files", "--others", "-z", "--", *relative)
  return {name for output in (tracked, untracked) for name in output.split("\0") if name}


def publish(root, lean, target, expected_branch, snapshot, protected, generated_inputs,
            message, directory, env, report):
  env = {**env, "GIT_TERMINAL_PROMPT": "0"}
  log = directory / "publication.log"
  file_lock = Path(git(root, env, "rev-parse", "--git-path", "joblight-publication.lock").strip())
  if not file_lock.is_absolute():
    file_lock = root / file_lock
  with file_lock.open("a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    current = branch(root, env)
    if not current.startswith("refs/heads/") or current != expected_branch:
      raise RuntimeError("checked-out branch changed or is detached; proof was not committed")
    sources, imports = proof_dependencies(lean, target, env)
    if any(snapshot.get(path) != path.read_bytes() for path in sources - set(protected)):
      raise RuntimeError("proof inputs changed after verification; proof was not committed")
    for path in protected:
      if not path.is_file() or path.read_bytes() != protected[path]:
        raise RuntimeError(f"protected proof input changed: {path}")
    summary = set(snapshot) & {target / "ProofRunSummary.json"}
    candidates = ((sources | summary) - set(protected)) | generated_inputs
    # Include tracked helpers retired by a successful replacement, including
    # when publication is retried separately with --publish-only.
    removed = set()
    if summary:
      stored = json.loads(snapshot[target / "ProofRunSummary.json"])
      retired = {target / name for name in stored.get("retired_helpers", [])}
      helpers = (target / "Auxs").relative_to(root)
      deleted = git(root, env, "ls-files", "--deleted", "-z", "--", str(helpers))
      removed = {root / name for name in deleted.split("\0") if name.endswith(".lean")}
      removed.intersection_update(retired)
      candidates.update(removed)
    if any(path.resolve() != path for path in candidates):
      raise RuntimeError("proof publication requires regular files within the query folder")
    prerequisites = (set(protected) | imports) - candidates
    dirty = dirty_paths(root, env, (path for path in prerequisites if path.is_relative_to(root)))
    if dirty:
      raise RuntimeError("commit the changed proof prerequisites first: " + ", ".join(sorted(dirty)))
    paths = sorted(dirty_paths(root, env, candidates))
    if not paths:
      report["publication"] = "no changes"
      return
    parent = git(root, env, "rev-parse", "HEAD").strip()
    upstream = git(root, env, "for-each-ref",
                   "--format=%(upstream:remotename)%00%(upstream:remoteref)%00%(upstream)", current)
    remote, destination, tracking_ref = upstream.rstrip("\n").split("\0")
    published_parent = (
      git(root, env, "for-each-ref", "--format=%(objectname)", tracking_ref).strip()
      if tracking_ref else None
    )
    expected_blobs = {
      name: git(root, env, "hash-object", "--", name).strip()
      for name in paths if root / name not in removed
    }
    for name in paths:
      path = root / name
      if path in removed:
        if path.exists():
          raise RuntimeError(f"retired helper reappeared before commit: {name}")
        continue
      expected = protected[path] if path in generated_inputs else snapshot[path]
      if path.read_bytes() != expected:
        raise RuntimeError(f"proof input changed before commit: {name}")
    untracked = git(root, env, "ls-files", "--others", "-z", "--", *paths)
    new = [path for path in untracked.split("\0") if path]
    if new:
      git(root, env, "add", "--intent-to-add", "--", *new, log=log)
    try:
      git(root, env, "commit", "--only", "-m", message, "--", *paths, log=log)
    except RuntimeError:
      if new and git(root, env, "rev-parse", "HEAD").strip() == parent:
        git(root, env, "reset", "--quiet", "--", *new, log=log)
      raise
    commit = git(root, env, "rev-parse", "HEAD").strip()
    report.update(publication="committed", proof_commit=commit)
    actual = git(root, env, "diff", "--name-only", "--no-renames", "-z", parent, commit, "--")
    if {path for path in actual.split("\0") if path} != set(paths):
      raise RuntimeError("commit contents differed from the verified proof paths; push skipped")
    for name, expected in expected_blobs.items():
      if git(root, env, "rev-parse", f"{commit}:{name}").strip() != expected:
        raise RuntimeError(f"committed contents changed after verification: {name}; push skipped")
    if not remote or not destination:
      raise RuntimeError("proof committed locally; the branch has no configured upstream")
    if published_parent != parent:
      raise RuntimeError("proof committed locally; push skipped because the branch was not aligned with its upstream")
    git(root, env, "push", "--no-follow-tags", "--", remote, f"{commit}:{destination}", log=log)
    report.update(publication="pushed", proof_upstream=f"{remote}:{destination}")
