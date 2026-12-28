#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout root}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000173-frege-depth-hierarchy/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with Shared dependencies available}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B "$here/bundle.py" "$src" >"$out/Arith173.lean"
python3 -I -B "$here/merge.py" >"$out/TrimArith.lean"
python3 -I -B "$here/assemble.py" >"$out/ArithmeticComparison.lean"
compile() {
  name=$1
  shift
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=65536 "$@" \
      -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1; then
    cat "$out/$name.log" >&2
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|error:|warning:' "$out/$name.log"; then exit 1; fi
}
compile Arith173 -Dlinter.all=false
test ! -s "$out/Arith173.log"
for name in TrimArith ArithmeticComparison; do
  compile "$name" -Dpp.fullNames=true -DmaxHeartbeats=1500000
  test "$(grep -c '^#print axioms ' "$out/$name.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$name.log")"
done
diff -u "$here/../trim173/expected.log" "$out/TrimArith.log"
diff -u "$here/expected.log" "$out/ArithmeticComparison.log"
cat "$out/ArithmeticComparison.log"
