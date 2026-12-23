#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/resources.XXXXXXXX")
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
for name in simulation bases compare grid; do
  python3 -B "$name.py" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
if [[ $# -eq 0 ]]; then
  echo "Python checks complete. Pass your crypto-notes Git directory for the Lean replay."
elif [[ $# -eq 1 ]]; then
  case "$1" in /*) src=$1 ;; *) src="$start/$1" ;; esac
  python3 -B replay.py "$src" > "$out/Stream.log"
  diff -u Stream.log "$out/Stream.log"
  echo "Stream OK"
else
  echo "Use bash check.sh [crypto-notes-directory]" >&2
  exit 2
fi
