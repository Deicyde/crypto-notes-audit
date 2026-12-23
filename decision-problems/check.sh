#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/decisionproofs.XXXXXXXX")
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
for name in presentations one_entry; do
  python3 -B "$name.py" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
if [[ ${1:-} = --quick ]]; then
  python3 -B branching.py > "$out/branching.log"
  head -n "$(wc -l < "$out/branching.log")" branching.log > "$out/small.log"
  diff -u "$out/small.log" "$out/branching.log"
  echo "branching small tests OK, large triangulations skipped"
else
  python3 -B branching.py --full > "$out/branching.log"
  diff -u branching.log "$out/branching.log"
  echo "both full triangulations OK"
fi
