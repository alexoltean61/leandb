#!/usr/bin/env bash
set -euo pipefail

source "$(dirname -- "${BASH_SOURCE[0]}")/common.sh"
export PATH="${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"

setup_system_dependencies
"$setup_dir/bwrap.sh"
if ! command -v rustup >/dev/null; then
    run_installer https://sh.rustup.rs --no-modify-path --default-toolchain stable -y
fi

"$setup_dir/aeneas.sh"
"$setup_dir/lean.sh"
