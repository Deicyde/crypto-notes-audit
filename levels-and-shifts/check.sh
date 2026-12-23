#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
start="$PWD"
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/levelsaudit.XXXXXXXX")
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
for name in tests gates check; do
  python3 -B "$name.py" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
  echo "$name OK"
done
if [[ $# -eq 0 ]]; then
  echo "Finite checks complete. To include the Lean checks, pass the source and built Mathlib directories."
  exit 0
elif [[ $# -ne 2 ]]; then
  echo "Use bash check.sh [source-directory built-mathlib-directory]" >&2
  exit 2
fi
case "$1" in /*) src=$1 ;; *) src="$start/$1" ;; esac
case "$2" in /*) mlib=$2 ;; *) mlib="$start/$2" ;; esac
python3 -B induction.py "$src" "$mlib" > "$out/induction.log"
diff -u induction.log "$out/induction.log"
echo "Both induction bounds OK"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
dir=notes/000181-shift-conjugacy-decidable/lean
tc=$(git -C "$src" show "$pin:$dir/lean-toolchain")
[[ $tc = leanprover/lean4:v4.34.1 ]]
export LEAN_PATH="$out:$mlib/.lake/build/lib/lean"
for dep in "$mlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d $dep ]]; then LEAN_PATH="$LEAN_PATH:$dep"; fi
done
mkdir -p "$out/ShiftConjugacy/Signs" "$out/ShiftConjugacy/DimensionModules"
for f in Definitions Equivalences Signs/Definitions DimensionModules/Vectors; do
  mod=ShiftConjugacy/$f
  git -C "$src" show "$pin:$dir/$mod.lean" > "$out/$mod.lean"
  lean "+$tc" -j1 -Dlinter.all=false --root="$out" -o "$out/$mod.olean" "$out/$mod.lean"
done
lean "+$tc" -j1 -DautoImplicit=false -DwarningAsError=true Representative.lean > "$out/Representative.log"
diff -u Representative.log "$out/Representative.log"
echo "Shift representative OK"
