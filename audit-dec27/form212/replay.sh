#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Path to pinned crypto-notes}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000212-weak-froberg-conjecture/lean \
  notes/000212-weak-froberg-conjecture/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env or an equivalent pinned Lean 4.34.1 search path}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B "$here/check.py" > "$out/check.log"
diff -u "$here/expected-python.log" "$out/check.log"
compile() {
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -DwarningAsError=true ${2:+"$2"} -R "$out" -o "$out/$1.olean" "$out/$1.lean" > "$out/$3" 2>&1; then
    cat "$out/$3"
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|warning:|error:' "$out/$3"; then exit 1; fi
}
if [ "${USE_CACHE:-0}" != 1 ]; then
  python3 -I -B "$here/bundle.py" "$repo" "$out"
  compile CubicBase -Dlinter.all=false build.log
fi
cp "$here/Cubes.lean" "$out/"
test "$(grep '^import ' "$out/Cubes.lean")" = 'import CubicBase'
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|set_option)([^[:alnum:]_]|$)' "$out/Cubes.lean"; then exit 1; fi
compile Cubes -DmaxHeartbeats=1000000 run.log
test "$(grep -c 'depends on axioms:' "$out/run.log")" -eq 7
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
