#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/hkaudit.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
for line in Path("SHA256SUMS.txt").read_text().splitlines():
    h, f = line.split("  ", 1)
    if sha256(Path(f).read_bytes()).hexdigest()!=h:
        raise SystemExit("Checksum mismatch in "+f)
print("Package checksums OK")
PY
if [[ $# -gt 0 ]]; then
  case "$1" in
    /*) tree=$1 ;;
    *) tree="$start/$1" ;;
  esac
else
  tree="$out/source"
  dir=notes/000168-unique-sink-query-lower-bound/code
  mkdir -p "$tree/$dir"
  for name in cube.py check.py; do
    curl -q --proto '=https' -fsSL --retry 3 --max-time 75 \
      "https://raw.githubusercontent.com/anthropics/crypto-notes/a9d52cd52f439085d5bcb306a8c318cd258878e9/$dir/$name" \
      -o "$tree/$dir/$name"
  done
fi
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false FaceCut.lean > "$out/FaceCut.log"
python3 -B counts.py > "$out/counts.log"
python3 -B face.py "$tree" --quick > "$out/quick.log"
python3 -B face.py "$tree" > "$out/face.log"
for name in FaceCut counts quick face; do
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
