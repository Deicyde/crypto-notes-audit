#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout root}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000206-real-ldc-superpolynomial-length/lean \
  notes/000206-real-ldc-superpolynomial-length/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env after building RealLDC.Codes.Decoders}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B "$here/finite.py" >"$out/finite.log"
diff -u "$here/finite.log" "$out/finite.log"
for f in Grid Events Closure Support Evaluation Blocks Incidence Affine Optimal Necessity Coins Exact Design; do
  cp "$here/$f.lean" "$out/"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|run_tac|set_option|partial)([^[:alnum:]_]|$)' "$out/$f.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" --tstack=65536 \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
    -DmaxHeartbeats=1600000 -o "$out/$f.olean" "$out/$f.lean" >"$out/$f.log" 2>&1; then
    cat "$out/$f.log" >&2
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|error[:(]|warning:' "$out/$f.log";then exit 1;fi
  test "$(grep -c '^#print axioms ' "$out/$f.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$f.log")"
  cat "$out/$f.log" >>"$out/combined.log"
done
test "$(wc -l <"$out/combined.log")" -eq 42
diff -u "$here/expected.log" "$out/combined.log"
cat "$out/combined.log" "$out/finite.log"
