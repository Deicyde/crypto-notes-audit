#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/depthfrege.XXXXXXXX")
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
python3 -B check.py > "$out/check.log"
diff -u check.log "$out/check.log"
echo "Finite examples OK"
if [[ $# == 0 ]]; then
  echo "Pass the pinned checkout in the built Lean environment to check all 22 declarations."
elif [[ $# == 1 ]]; then
  case "$1" in /*) src=$1 ;; *) src="$start/$1" ;; esac
  python3 -B replay.py "$src" > "$out/Lean.log" || { cat "$out/Lean.log"; exit 1; }
  diff -u Lean.log "$out/Lean.log"
  echo "All 22 Lean axiom reports matched"
else
  echo "Use bash check.sh [pinned-crypto-notes-directory]" >&2
  exit 2
fi
