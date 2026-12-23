#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/wordaudit.XXXXXXXX")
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
for name in Runs Split; do
  lean +leanprover/lean4:v4.34.1 -DautoImplicit=false "$name.lean" > "$out/$name.log"
done
for name in indices two_runs; do
  python3 -B "$name.py" > "$out/$name.log"
done
for name in Runs Split indices two_runs; do
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
if [[ $# -eq 0 ]]; then
  echo "Standalone checks complete. To include Label.lean, pass the source and built Mathlib directories."
elif [[ $# -eq 2 ]]; then
  case "$1" in /*) src=$1 ;; *) src="$start/$1" ;; esac
  case "$2" in /*) mlib=$2 ;; *) mlib="$start/$2" ;; esac
  python3 -B replay.py "$src" "$mlib" > "$out/Label.log"
  diff -u Label.log "$out/Label.log"
  echo "Label OK"
else
  echo "Use bash check.sh [source-directory built-mathlib-directory]" >&2
  exit 2
fi
