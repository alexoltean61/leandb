#!/usr/bin/env bash
set -euo pipefail

source "$(dirname -- "${BASH_SOURCE[0]}")/common.sh"
export PATH="${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"

setup_aeneas_checkout
charon_rev=$(awk '!/^#/ && NF { print $1; exit }' "$aeneas_dir/charon-pin")
[[ "$charon_rev" =~ ^[0-9a-f]{40}$ ]] || fail "Could not read the Charon pin from aeneas/charon-pin."
charon_dir="$aeneas_dir/charon"
pinned_checkout https://github.com/AeneasVerif/charon "$charon_rev" "$charon_dir"

if [[ ! -x "$charon_dir/bin/charon" || ! -x "$charon_dir/bin/charon-driver" ]] ||
    [[ $("$charon_dir/bin/charon" version) != *"($charon_rev)" ]]; then
    require_command rustup
    require_command cargo
    (
        cd -- "$charon_dir/charon"
        CHARON_GIT_COMMIT="$charon_rev" cargo build --locked --release \
            --bin charon --bin charon-driver --target-dir "$PWD/target"
    )
    mkdir -p -- "$charon_dir/bin"
    install -m 755 "$charon_dir/charon/target/release/charon" \
        "$charon_dir/charon/target/release/charon-driver" "$charon_dir/bin/"
fi

"$charon_dir/bin/charon" version
