#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout root}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000151-majority-superquadratic-formulas/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with the required modules available}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
compile() {
  name=$1
  shift
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=65536 -DmaxHeartbeats=1600000 "$@" \
      -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1; then
    cat "$out/$name.log" >&2
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|error[:(]|warning:' "$out/$name.log"; then exit 1; fi
}
for name in Apx151 Shrink151 Bound151; do
  python3 -I -B "$here/bundle.py" "$src" "$name" >"$out/$name.lean"
  compile "$name" -Dlinter.all=false
  test ! -s "$out/$name.log"
done
python3 -I -B "$here/assemble.py" >"$out/Compare151.lean"
compile Compare151 -Dpp.fullNames=true
test "$(grep -c '^#print axioms ' "$out/Compare151.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/Compare151.log")"
diff -u "$here/expected.log" "$out/Compare151.log"
python3 -I -B "$here/finite.py" >"$out/example.log"
diff -u "$here/example.log" "$out/example.log"
cat "$out/Compare151.log" "$out/example.log"
