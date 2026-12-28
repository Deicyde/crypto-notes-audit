#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Path to pinned crypto-notes}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000154-matching-no-small-sdp/lean \
  notes/000154-matching-no-small-sdp/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env or an equivalent pinned Lean 4.34.1 search path}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
compile() {
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 --tstack=65536 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -DwarningAsError=true ${2:+"$2"} -R "$out" -o "$out/$1.olean" "$out/$1.lean" > "$out/$3" 2>&1; then
    cat "$out/$3"
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|warning:|error:' "$out/$3"; then exit 1; fi
}
base="$here/../lifts154"
python3 -I -B "$here/finite.py" >"$out/finite.log"
diff -u "$here/finite.log" "$out/finite.log"
python3 -I -B "$base/bundle.py" "$repo" "$out"
compile LiftBase -Dlinter.all=false build.log
for f in Binary Residual Factor Orbit Signs Ports; do
  if test "$f" = Binary; then
    cp "$base/Binary.lean" "$out/"
  else
    cp "$here/$f.lean" "$out/"
  fi
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|set_option)([^[:alnum:]_]|$)' "$out/$f.lean"; then exit 1; fi
  compile "$f" -DmaxHeartbeats=1600000 "$f.log"
  test "$(grep -c '^#print axioms ' "$out/$f.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$f.log")"
  if test "$f" = Binary; then
    diff -u "$base/expected.log" "$out/Binary.log"
  else
    cat "$out/$f.log" >>"$out/combined.log"
  fi
done
diff -u "$here/expected.log" "$out/combined.log"
cat "$out/combined.log" "$out/finite.log"
