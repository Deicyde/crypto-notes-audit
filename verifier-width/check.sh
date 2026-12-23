#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/verifiers.XXXXXXXX")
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
if [[ $# == 0 ]]; then
  for name in clean deadlines tower power_only endpoints residues; do
    python3 -B "$name.py" > "$out/$name.log"
    diff -u "$name.log" "$out/$name.log"
    echo "$name OK"
  done
  echo "For the five Lean declarations pass the pinned upstream checkout in its build environment."
elif [[ $# == 1 ]]; then
  case "$1" in /*) src=$1 ;; *) src="$start/$1" ;; esac
  sh ./replay.sh "$src"
  echo "All six Python and both Lean logs matched."
else
  echo "Use bash check.sh [pinned-crypto-notes-directory]" >&2
  exit 2
fi
