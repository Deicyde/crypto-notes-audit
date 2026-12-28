#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned source checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000165-ram-nondeterministic-linear-time/lean \
    notes/000165-ram-nondeterministic-linear-time/tex \
    notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with RamLinearTime.Automata available}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B "$here/prepare.py" "$here/../../note-165/Promise.lean" >"$out/Promise.lean"
cp "$here/KeyCheck.lean" "$here/Format.lean" "$here/Impact.lean" "$here/Adjacent.lean" "$out/"
python3 -I -B "$here/samples.py" >"$out/samples.log"
diff -u "$here/samples.log" "$out/samples.log"
# Independent replay with all proof bodies in one fresh module.
{
  echo 'import RamLinearTime.Automata'
  echo 'import RamLinearTime.Automata.Membership'
  echo 'import RamLinearTime.InMemory.OfLibrary'
  for part in Promise KeyCheck Format Impact Adjacent;do
    echo 'section'
    sed '/^import /d' "$out/$part.lean"
    printf '\nend\n'
  done
} >"$out/Comparison.lean"
for f in Comparison;do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|run_tac|set_option|partial)([^[:alnum:]_]|$)' "$out/$f.lean";then exit 1;fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" --tstack=65536 \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -Dpp.fullNames=true -DmaxHeartbeats=1600000 -o "$out/$f.olean" "$out/$f.lean" >"$out/$f.log" 2>&1;then
    cat "$out/$f.log" >&2
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|error[:(]|warning:' "$out/$f.log";then exit 1;fi
  test "$(grep -c '^#print axioms ' "$out/$f.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$f.log")"
  cat "$out/$f.log" >>"$out/combined.log"
done
test "$(wc -l <"$out/combined.log")" -eq 40
diff -u "$here/expected.log" "$out/combined.log"
cat "$out/combined.log" "$out/samples.log"
