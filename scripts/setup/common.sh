#!/usr/bin/env bash

setup_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd -- "$setup_dir/../.." && pwd)

fail() {
    printf '%s\n' "$*" >&2
    exit 1
}

require_command() {
    command -v "$1" >/dev/null || fail "Install $1 before running this setup script."
}

setup_system_dependencies() {
    local package
    local -a missing=()
    if [[ "$(uname -s)" == Darwin ]]; then
        require_command brew
        for package in git curl opam pkg-config gmp; do
            if [[ "$package" != gmp ]] && command -v "$package" >/dev/null; then
                continue
            fi
            if [[ -z "$(brew list --versions "$package" 2>/dev/null)" ]]; then
                missing+=("$package")
            fi
        done
        if [[ -n "${missing[0]:-}" ]]; then
            brew install "${missing[@]}"
        fi
    elif command -v apt-get >/dev/null && command -v dpkg-query >/dev/null; then
        for package in git curl opam pkg-config libgmp-dev; do
            if [[ "$package" != libgmp-dev ]] && command -v "$package" >/dev/null; then
                continue
            fi
            if [[ "$(dpkg-query -W -f='${db:Status-Status}' "$package" 2>/dev/null)" != installed ]]; then
                missing+=("$package")
            fi
        done
        if [[ -n "${missing[0]:-}" ]]; then
            if [[ $EUID -eq 0 ]]; then
                apt-get update
                apt-get install -y "${missing[@]}"
            else
                require_command sudo
                sudo apt-get update
                sudo apt-get install -y "${missing[@]}"
            fi
        fi
    else
        fail "Install Git, curl, OPAM, pkg-config, and the GMP development headers. Then run the individual scripts in scripts/setup/."
    fi
}

run_installer() (
    local url=$1 installer
    shift
    require_command curl
    installer=$(mktemp)
    trap 'rm -f -- "$installer"' EXIT
    curl --proto '=https' --tlsv1.2 --fail --silent --show-error --location \
        "$url" --output "$installer"
    sh "$installer" "$@"
)

pinned_checkout() {
    local url=$1 revision=$2 directory=$3
    if [[ ! -e "$directory" && ! -L "$directory" ]]; then
        git clone --no-checkout "$url" "$directory"
        git -C "$directory" checkout --detach "$revision"
    fi

    check_pinned_checkout "$revision" "$directory"
}

check_pinned_checkout() {
    local revision=$1 directory=$2 checkout_root
    checkout_root=$(git -C "$directory" rev-parse --show-toplevel 2>/dev/null) ||
        fail "$directory is not a Git checkout."
    [[ "$checkout_root" == "$(cd -- "$directory" && pwd -P)" ]] ||
        fail "$directory is not the root of a Git checkout."
    [[ "$(git -C "$directory" rev-parse HEAD)" == "$revision" ]] ||
        fail "$directory is at a different revision. Use commit $revision or move the checkout aside and rerun setup."
    git -C "$directory" diff --quiet HEAD -- ||
        fail "$directory has tracked changes. Move the checkout aside or restore the pinned sources before running setup."
}

setup_aeneas_checkout() {
    require_command git
    if ! aeneas_rev=$(git -C "$repo_root" rev-parse --verify :aeneas 2>/dev/null); then
        [[ -z "$(git -C "$repo_root" ls-files --stage -- aeneas)" ]] ||
            fail "Resolve the Aeneas submodule's Git index entries before running setup."
        aeneas_rev=7a7f1877748970de106198d786a12e5a247cf193
        git -C "$repo_root" update-index --add --cacheinfo "160000,$aeneas_rev,aeneas" -- .gitmodules
    fi
    aeneas_dir="$repo_root/aeneas"
    git -C "$repo_root" submodule update --init --checkout -- aeneas
    check_pinned_checkout "$aeneas_rev" "$aeneas_dir"
}
