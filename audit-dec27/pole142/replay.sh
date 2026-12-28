#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout root}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000142-four-sphere-recognition-undecidable/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with the six rebuilt dependencies available}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
# The first builds use individual files. Replay their proof bodies together.
{
  echo 'import FourSphere.Consequences.Suspension'
  echo 'import FourSphere.Consequences.FiveManifolds'
  echo 'import End142'
  for part in Base Charts Shell Deletion Promise Outer Direct;do
    echo 'section'
    sed '/^import /d' "$here/$part.lean"
    printf '\nend\n'
  done
} >"$out/Comparison.lean"
for name in Comparison; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/$name.lean";then exit 1;fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=65536 -DmaxHeartbeats=1600000 \
      -Dpp.fullNames=true -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1; then
    cat "$out/$name.log" >&2
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|error[:(]|warning:' "$out/$name.log";then exit 1;fi
  test "$(grep -c '^#print axioms ' "$out/$name.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$name.log")"
  cat "$out/$name.log" >>"$out/combined.log"
done
test "$(wc -l <"$out/combined.log")" -eq 27
diff -u "$here/expected.log" "$out/combined.log"
cat "$out/combined.log"
