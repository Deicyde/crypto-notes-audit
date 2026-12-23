#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/proofscope.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
for row in Path('SHA256SUMS.txt').read_text().splitlines():
    digest, name = row.split('  ', 1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Checksum mismatch in {name}")
print("Package checksums OK")
PY
for name in Diagonal Odd215 Potential; do
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$name.lean" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
for name in costs exponents graph214 influence odd215_check pivots profiles rounds; do
  python3 -B "$name.py" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
