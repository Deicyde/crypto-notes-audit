#!/bin/sh
set -eu
cd "$(dirname "$0")"
repo=$(CDPATH='' cd -- "${1:?Path to pinned crypto-notes}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000208-polynomial-fourier-growth/lean \
  notes/000208-polynomial-fourier-growth/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use the pinned build of Shared.Algebra.MvPolynomial.Functions}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B slices.py "$repo" >"$out/Base208.lean"
for m in Table Scalar Clifford Gamma Projection Classify Split Cut Fields Sizes Real; do
  cp "$m.lean" "$out/"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|set_option|run_tac|partial)([^[:alnum:]_]|$)' "$out"/*.lean; then exit 1; fi
(
  cd "$out"
  for m in Base208 Table Scalar Clifford Gamma Projection Classify Split Cut Fields Sizes Real; do
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
      -DmaxHeartbeats=2500000 --tstack=65536 -o "$m.olean" "$m.lean" >"$m.log" 2>&1; then
      cat "$m.log" >&2
      exit 1
    fi
    cat "$m.log" >> lean.log
  done
  if grep -E 'sorryAx|warning:|error:' lean.log; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' lean.log)" -eq 74
)
diff -u expected.log "$out/lean.log"
python3 -I -B check.py >"$out/python.log"
diff -u expected-python.log "$out/python.log"
python3 -I -B fields.py >"$out/finite.log"
diff -u expected-fields.log "$out/finite.log"
cat "$out/lean.log"
