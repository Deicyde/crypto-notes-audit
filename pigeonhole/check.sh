#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/pigeons.XXXXXXXX")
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
  for name in check cover crossings gates; do
    python3 -B "$name.py" > "$out/$name.log"
    diff -u "$name.log" "$out/$name.log"
    echo "$name OK"
  done
  echo "For all eleven Lean declarations run bash check.sh --lean in the pinned build environment."
elif [[ $# == 1 && "$1" == "--lean" ]]; then
  sh ./replay.sh > "$out/all.log" || { cat "$out/all.log"; exit 1; }
  cat check.log cover.log crossings.log gates.log lean.log span.log > "$out/expected.log"
  diff -u "$out/expected.log" "$out/all.log"
  echo "All four Python and both Lean logs matched."
else
  echo "Use bash check.sh [--lean]" >&2
  exit 2
fi
