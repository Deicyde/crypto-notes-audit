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
python3 -I -B "$here/assemble.py" >"$out/Full.lean"
python3 -I -B "$here/consequence.py" "$src" >"$out/Downstream.lean"
python3 -I -B "$here/round.py" "$src" >"$out/Rounded.lean"
python3 -I -B "$here/outcomes.py" "$src" >"$out/Outcomes.lean"
python3 -I -B "$here/strict.py" "$here/../../note-165/Promise.lean" >"$out/Strict.lean"
python3 -I -B "$here/memory.py" "$src" >"$out/Memory.lean"
cp "$here/Silence.lean" "$here/Alternative.lean" "$out/"
# Preserve the separation of the positive construction, the conditional proof
# and the independent program transformation. Replay the five applications
# of the conditional proof in one module, apart from the actual speedup proofs.
{
  echo 'import Downstream'
  echo 'import Silence'
  sed -n '/^import RamLinearTime[.]/p' "$out/Outcomes.lean"
  for part in Alternative Rounded Outcomes Strict Memory;do
    echo 'section'
    sed '/^import /d' "$out/$part.lean"
    printf '\nend\n'
  done
} >"$out/Applications.lean"
for f in Full Downstream Silence Applications;do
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
test "$(wc -l <"$out/combined.log")" -eq 100
diff -u "$here/expected.log" "$out/combined.log"
cat "$out/combined.log"
