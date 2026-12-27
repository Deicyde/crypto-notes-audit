#!/bin/bash
set -euo pipefail
source_repo="$(cd "${1:?pass the upstream checkout as the first argument}" && pwd)"
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 -B replay.py "$source_repo" > "$tmp/Bound.lean"
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$tmp/Bound.lean" | diff -u Cost.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Blocks.lean | diff -u Blocks.log -
