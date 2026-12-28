#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout root}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000178-graph-isomorphism-n-log-n/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with Shared dependencies available}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for name in Choice178 Run178 Alg178; do
  python3 -I -B "$here/bundle.py" "$src" "$name" >"$out/$name.lean"
done
python3 -I -B "$here/merge.py" >"$out/Trials178.lean"
python3 -I -B "$here/assemble.py" >"$out/Comparison178.lean"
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
for name in Choice178 Run178 Alg178; do
  compile "$name" -Dlinter.all=false
  test ! -s "$out/$name.log"
done
for name in Trials178 Comparison178; do
  compile "$name" -Dpp.fullNames=true
  test "$(grep -c '^#print axioms ' "$out/$name.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$name.log")"
done
diff -u "$here/../guess178/expected.log" "$out/Trials178.log"
diff -u "$here/expected.log" "$out/Comparison178.log"
cat "$out/Comparison178.log"
