#!/usr/bin/env bash
set -euo pipefail

source "$(dirname -- "${BASH_SOURCE[0]}")/common.sh"

"$setup_dir/charon.sh"
setup_aeneas_checkout

if [[ -x "$aeneas_dir/bin/aeneas" ]] &&
    version=$("$aeneas_dir/bin/aeneas" -version) &&
    [[ "$version" =~ ^aeneas\ ([0-9a-f]{7,40})$ && "$aeneas_rev" == "${BASH_REMATCH[1]}"* ]]; then
    printf '%s\n' "$version"
    exit 0
fi

require_command opam
make_command=make
if command -v gmake >/dev/null; then
    make_command=gmake
fi
require_command "$make_command"
[[ $("$make_command" --version) == "GNU Make"* ]] || fail "Install GNU Make to build Aeneas."

if ! opam switch list --short >/dev/null 2>&1; then
    opam init --bare --no-setup --yes
fi
if ! opam switch list --short | grep -Fx '5.3.0' >/dev/null; then
    opam switch create 5.3.0 ocaml-base-compiler.5.3.0 --no-switch --yes
fi

opam install --switch=5.3.0 --yes dune calendar core_unix domainslib easy_logging \
    logs menhir ocamlformat.0.27.0 ocamlgraph odoc ppx_deriving ppx_deriving_yojson \
    progress unionFind visitors yojson zarith
(
    cd -- "$aeneas_dir"
    AENEAS_VERSION="$aeneas_rev" opam exec --switch=5.3.0 -- "$make_command" build-bin-dir
)
"$aeneas_dir/bin/aeneas" -version
