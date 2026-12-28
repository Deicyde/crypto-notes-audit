#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned source checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000165-ram-nondeterministic-linear-time/lean \
  notes/000165-ram-nondeterministic-linear-time/tex \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env after building the modules in the README}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B "$here/assemble.py" "$here/../clock165/Clock165.lean" >"$out/Budget.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|run_tac|set_option|partial)([^[:alnum:]_]|$)' "$out/Budget.lean";then exit 1;fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" --tstack=65536 \
  -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -Dpp.fullNames=true -DmaxHeartbeats=1600000 -DmaxRecDepth=4096 \
  -o "$out/Budget.olean" "$out/Budget.lean" >"$out/lean.log" 2>&1;then
  cat "$out/lean.log" >&2
  exit 1
fi
if grep -E 'sorryAx|uses .*sorry|error[:(]|warning:' "$out/lean.log";then exit 1;fi
test "$(grep -c '^#print axioms ' "$out/Budget.lean")" -eq 10
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 10
diff -u "$here/expected.log" "$out/lean.log"
python3 -I -B "$here/finite.py" >"$out/finite.log"
diff -u "$here/finite.log" "$out/finite.log"
cat "$out/lean.log" "$out/finite.log"
