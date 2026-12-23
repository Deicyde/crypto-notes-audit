#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  echo "Usage: sh reproduce.sh /path/to/crypto-notes" >&2
  exit 2
fi
src=$(cd "$1" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt
else
  LC_ALL=C shasum -a 256 -c SHA256SUMS.txt
fi
cmp arithmetic/Bounds.lean checker/fixture/BoundsReview/Bounds.lean
(cd arithmetic
 lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -o "$out/Bounds.olean" Bounds.lean > "$out/bounds.log"
 LEAN_PATH="$out" lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Range.lean > "$out/range.log"
 diff -u Range.log "$out/range.log")
sh checker/prepare.sh "$src" "$out/source"
sh paper/test_patch.sh "$src" > "$out/tex.log" || { cat "$out/tex.log"; exit 1; }
diff -u results/typesetting.log "$out/tex.log"
echo "Arithmetic, source preparation and paper checks passed."
python3 -B checker/test_exits.py
python3 -B checker/test_verdict.py "$src" --save "$out/logs" > "$out/tests.log"
diff -u results/tests.log "$out/tests.log"
echo "All checker verdicts and exit codes matched."
