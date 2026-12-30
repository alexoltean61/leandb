#!/usr/bin/env bash

demo_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd) || exit 1
python=python3
if [[ -x "$demo_dir/.venv/bin/python" ]]; then
  python="$demo_dir/.venv/bin/python"
elif [[ -x "$demo_dir/../.venv/bin/python" ]]; then
  python="$demo_dir/../.venv/bin/python"
fi

if ! IFS= read -rsp 'Azure AI Foundry API key: ' FOUNDRY_API_KEY; then
  printf '\n' >&2
  exit 1
fi
printf '\n' >&2
if [[ -z "${FOUNDRY_API_KEY//[[:space:]]/}" ]]; then
  printf 'An Azure AI Foundry API key is required.\n' >&2
  exit 1
fi

export FOUNDRY_API_KEY
export PATH="$PATH:${CARGO_HOME:-$HOME/.cargo}/bin:${ELAN_HOME:-$HOME/.elan}/bin"
exec "$python" "$demo_dir/app.py" "$@"
