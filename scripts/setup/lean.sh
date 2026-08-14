#!/usr/bin/env bash
set -euo pipefail

source "$(dirname -- "${BASH_SOURCE[0]}")/common.sh"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

setup_aeneas_checkout

if ! command -v elan >/dev/null; then
    run_installer https://elan.lean-lang.org/elan-init.sh --no-modify-path --default-toolchain none -y
fi

cd -- "$repo_root/lean"
toolchain=$(<lean-toolchain)
elan toolchain install "$toolchain"
elan run "$toolchain" lean --version
elan run "$toolchain" lake exe cache get
elan run "$toolchain" lake build Aeneas
