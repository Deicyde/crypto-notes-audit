#!/bin/sh
# From the unpacked directory, run sh replay.sh /path/to/crypto-notes
set -eu
if [ "$#" -ne 1 ]; then
  echo "Usage: sh replay.sh /path/to/crypto-notes" >&2
  exit 2
fi
source_dir=$(cd "$1" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt
else
  shasum -a 256 -c SHA256SUMS.txt
fi
check_lean() {
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$1.lean" > "$out/lean.log"
  diff -u "$1.log" "$out/lean.log"
  echo "$1.lean matched"
}
check_python() {
  name=$1
  shift
  python3 -B "$name.py" "$@" > "$out/python.log"
  diff -u "$name.log" "$out/python.log"
  echo "$name.py matched"
}
check_python goldreich/compare "$source_dir"
check_python goldreich/metadata "$source_dir"
check_lean goldreich/Bounds
check_lean finding-56/Room
check_python finding-56/parameters
check_python finding-58/check
python3 -B finding-56/parameters.py "$source_dir/notes/000211-partition-rank-vs-analytic-rank"
python3 -B finding-58/check.py "$source_dir/notes/000216-cubic-bisection-tree-bound"
echo "All six logs matched. Both additional source comparisons passed."
