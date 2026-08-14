#!/usr/bin/env bash
set -euo pipefail
repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
data_dir="${1:-$repo_root/data/imdb/sf1}"
archive="$(dirname -- "$data_dir")/imdb.tgz"
mkdir -p -- "$(dirname -- "$archive")"
if [[ -f "$data_dir/.download-complete" ]]; then
  echo "IMDb already extracted at $data_dir"
  exit 0
fi
if [[ ! -f "$archive" ]]; then
  curl --fail --location --retry 3 --continue-at - \
    --output "$archive.part" https://event.cwi.nl/da/job/imdb.tgz
  mv -- "$archive.part" "$archive"
fi
# Extract only regular CSV files; never use archive paths as filesystem paths.
python3 - "$archive" "$data_dir" <<'PY'
import pathlib
import shutil
import sys
import tarfile
import tempfile

archive, destination = map(pathlib.Path, sys.argv[1:])
required = {f"{name}.csv" for name in (
  "title", "cast_info", "movie_companies", "movie_info", "movie_info_idx", "movie_keyword"
)}
with tempfile.TemporaryDirectory(prefix="imdb-extract-", dir=destination.parent) as tmp:
  staging = pathlib.Path(tmp)
  found = set()
  with tarfile.open(archive, "r:gz") as bundle:
    for member in bundle:
      name = pathlib.PurePosixPath(member.name).name
      if not member.isfile() or not name.endswith(".csv"):
        continue
      if name in found:
        raise ValueError(f"duplicate CSV in archive: {name}")
      found.add(name)
      with bundle.extractfile(member) as source, (staging / name).open("wb") as target:
        shutil.copyfileobj(source, target)
  if missing := required - found:
    raise ValueError(f"archive missing required CSVs: {sorted(missing)}")
  destination.mkdir(parents=True, exist_ok=True)
  for source in staging.iterdir():
    source.replace(destination / source.name)
  (destination / ".download-complete").touch()
print(f"IMDb extracted at {destination}")
PY
