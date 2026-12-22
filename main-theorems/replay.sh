#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "${1:?Pass the crypto-notes checkout as the first argument}" && pwd)"
cd "$here"
if git -C "$root" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  test "$(git -C "$root" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9 || { echo 'Use the pinned revision in README.md.' >&2; exit 1; }
fi
bash main_ram/replay.sh "$root" | diff -u main_ram/result.log -
bash main_ram/library/replay.sh "$root" | diff -u main_ram/library/result.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false main_ram/WidthBounds.lean | diff -u main_ram/width.log -
bash main_reduction/replay.sh "$root" | diff -u main_reduction/result.log -
python3 main_reduction/check_lengths.py | diff -u main_reduction/lengths.log -
echo 'All four Lean checks and the independent finite check matched the recorded results.'
