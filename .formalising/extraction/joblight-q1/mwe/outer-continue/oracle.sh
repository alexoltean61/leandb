#!/usr/bin/env bash
set -u
set -o pipefail
workspace="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)" || exit
root="$(cd -- "$workspace/../../../../.." && pwd)" || exit
variant="$1"
output="$root/results/extraction/joblight-q1/mwe/outer-continue"
run="$output/$variant"
mkdir -p "$run/lean"
count_file="$output/oracle-count"
count=0
if [ -f "$count_file" ]; then read -r count < "$count_file"; fi
if [ "$count" -ge 12 ]; then echo 'ESCALATE: oracle budget exhausted' >&2; exit 125; fi
count=$((count+1))
printf '%s\n' "$count" > "$count_file"
printf 'ORACLE_RUN=%s VARIANT=%s\n' "$count" "$variant" | tee "$run/status.log"
nice -n 19 "$root/aeneas/charon/bin/charon" rustc --preset=aeneas --dest-file "$run/repro.llbc" -- --crate-name repro --crate-type lib --edition 2024 "$workspace/$variant.rs" --out-dir "$run" 2>&1 | tee "$run/charon.log"
charon_status=${PIPESTATUS[0]}
printf 'CHARON_STATUS=%s\n' "$charon_status" | tee -a "$run/status.log"
if [ "$charon_status" -ne 0 ]; then exit "$charon_status"; fi
nice -n 19 "$root/aeneas/bin/aeneas" -backend lean -sequential -no-progress-bar -print-error-emitters "$run/repro.llbc" -dest "$run/lean" 2>&1 | tee "$run/aeneas.log"
aeneas_status=${PIPESTATUS[0]}
printf 'AENEAS_STATUS=%s\n' "$aeneas_status" | tee -a "$run/status.log"
exit "$aeneas_status"
