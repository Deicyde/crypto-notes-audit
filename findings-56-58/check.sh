#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
root=$(cd "${1:?Pass the path to anthropics/crypto-notes}" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/check5658.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
for row in Path('SHA256SUMS.txt').read_text().splitlines():
    digest, name = row.split('  ', 1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Checksum mismatch in {name}")
print('Package checksums OK')
PY
for name in Cutoff Blend EndpointBudget; do
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$name.lean" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
python3 -B grid_cutoff.py > "$out/grid_cutoff.log"
python3 -B endpoint_budget.py "$root/notes/000216-cubic-bisection-tree-bound" > "$out/endpoint_budget.log"
for name in grid_cutoff endpoint_budget; do
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
bash check-first58.sh "$root" > "$out/First.log"
head -n 1 "$out/First.log"
grep -q '^Lean (version 4\.34\.1,' "$out/First.log"
tail -n +2 First.log > "$out/expected"
tail -n +2 "$out/First.log" > "$out/actual"
diff -u "$out/expected" "$out/actual"
echo 'First round OK'
