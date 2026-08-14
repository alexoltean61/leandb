#!/usr/bin/env bash
set -euo pipefail

source "$(dirname -- "${BASH_SOURCE[0]}")/common.sh"

if [[ "$(uname -s)" != Linux ]]; then
    echo "Bubblewrap setup is only needed on Linux."
    exit 0
fi

as_root() {
    if [[ $EUID -eq 0 ]]; then
        "$@"
    else
        require_command sudo
        sudo "$@"
    fi
}

restriction=/proc/sys/kernel/apparmor_restrict_unprivileged_userns
profile=/etc/apparmor.d/bwrap-userns-restrict
extra_profile=/usr/share/apparmor/extra-profiles/bwrap-userns-restrict
needs_profile=false
packages=()

if ! command -v bwrap >/dev/null; then
    packages+=(bubblewrap)
fi

if [[ -r "$restriction" && "$(<"$restriction")" == 1 ]]; then
    needs_profile=true
    if [[ ! -f "$profile" && ! -f "$extra_profile" ]]; then
        packages+=(apparmor-profiles)
    fi
    if ! command -v apparmor_parser >/dev/null; then
        packages+=(apparmor-utils)
    fi
fi

if (( ${#packages[@]} )); then
    command -v apt-get >/dev/null ||
        fail "Install these packages with your distribution's package manager: ${packages[*]}"
    as_root apt-get update
    as_root apt-get install -y "${packages[@]}"
fi

if [[ "$needs_profile" == true ]]; then
    if [[ ! -f "$profile" ]]; then
        [[ -f "$extra_profile" ]] || fail "Bubblewrap AppArmor profile is missing: $extra_profile"
        as_root install -m 0644 "$extra_profile" "$profile"
    fi
    as_root apparmor_parser -r "$profile"
fi

bwrap --version
if ! bwrap --unshare-user --unshare-net --ro-bind / / -- /bin/true; then
    fail "Bubblewrap could not start its sandbox. Check the error above before running a proof."
fi
echo "Bubblewrap sandbox check passed."
