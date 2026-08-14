# Bounded checked-add isolation

Proposer/bisector: /root/propose_prototype_add_fix. Oracle variants used: 3 / 3; no further variant runs. Shrink: reduce scan_cast to checked indexed store; scalar control removes indexing/mutation and failure disappears. Grow/control restores indexed store with fresh scalar binding. Self-contained Rust functions, no project imports. Bounded minimal reproduction, not exhaustive token-minimality.

| Variant | Charon | Aeneas | Observation |
| --- | ---: | ---: | --- |
| original | 0 | 1 | Unimplemented binary operation at original.rs:1:97-108, InterpExpressions.ml:1153; emitted partial Lean with missing body |
| scalar | 0 | 0 | Repro.lean generated |
| proposed | 0 | 0 | Repro.lean generated |

Pins: Aeneas 7a7f1877748970de106198d786a12e5a247cf193; Charon HEAD/charon-pin e68dadd56293b3675a1fd7d866cd829aaa02d48e. Lean cache refreshed by parent. No lake build by bisector.

Commands run separately for variant=original, scalar, proposed, from repository root (absolute workspace path):

```bash
set -o pipefail
root="$(pwd)"
workspace="$root/.formalising/extraction/joblight/optimizedv2-prototype/mwe/checked-add"
variant=original # separately scalar, then proposed
run="$root/results/extraction/joblight/optimizedv2-prototype/mwe/checked-add/$variant"
mkdir -p "$run/lean"
nice -n 19 "$root/aeneas/charon/bin/charon" rustc --preset=aeneas --dest-file "$run/repro.llbc" -- --crate-name repro --crate-type lib --edition 2024 "$workspace/$variant.rs" --out-dir "$run"
charon_status=$?
if [ "$charon_status" -ne 0 ]; then exit "$charon_status"; fi
nice -n 19 "$root/aeneas/bin/aeneas" -backend lean -sequential -no-progress-bar -print-error-emitters "$run/repro.llbc" -dest "$run/lean"
aeneas_status=$?
exit "$aeneas_status"
```

Tool statuses captured directly, never inferred from log tail. Original standalone Aeneas status is 1; full-source abort-on-error run was 2. Both report the same diagnostic. Partial generated Lean is not translation success. Generated output was not edited; bisector applied no target fix and wrote no gate token.
