#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the upstream checkout}" && pwd)
audit=$(CDPATH='' cd -- "$root/../.." && pwd)
test "$(git -C "$repo" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
git -C "$repo" diff --quiet HEAD -- notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$audit/note-172/extract.py" "$audit/note-172/Body.txt" "$tmp/"
cd "$tmp"
python3 -B extract.py "$repo"
cmp LiftingCheck.lean "$audit/note-172/LiftingCheck.lean"
python3 -B - "$root/Toggle.lean" <<'PY'
from pathlib import Path
import sys
# Reuse only the definition extracts, excluding all earlier audit proofs.
base = Path("LiftingCheck.lean").read_text().partition("end CircuitBounds\n")[0]
body = Path(sys.argv[1]).read_text().split("noncomputable section\n",1)[1]
assert "namespace Audit" not in base and body.count('namespace CircuitBounds.Toggle')==1
body = body.replace('namespace CircuitBounds.Toggle','namespace CircuitBounds.Toggle\nlocal notation "ℕ" => Nat')
Path("ToggleCheck.lean").write_text(base+"end CircuitBounds\n"+body)
PY
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -Dlinter.all=false ToggleCheck.lean > out.log 2>&1; then
  cat out.log
  exit 1
fi
cat out.log
if grep -Eq 'sorryAx|uses .*sorry|error[:(]' out.log; then exit 1; fi
diff -u "$root/expected.log" out.log
