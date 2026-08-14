#!/usr/bin/env bash
# Extract a JOB-light implementation by selector or path.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
if (( $# > 1 )); then
  echo "Usage: $0 [implementation-or-source-folder]" >&2
  exit 2
fi
exec python3 "$repo_root/scripts/extraction/extract-joblight.py" "${1:-nested-loop}" --queries "${QUERIES:-all}"
