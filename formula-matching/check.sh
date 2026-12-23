#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/circuits145.XXXXXXXX")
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
for name in bounds active_blocks witness154 affine154 errors154; do
  python3 -B "$name.py" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
