#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ../../v1-audit/143/Partition.lean Fibers.lean "$out/"
(
  cd "$out"
  export LEAN_PATH="$out"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Partition.lean Fibers.lean; then exit 1; fi
  for f in Partition Fibers; do
    if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true "$f.lean" -o "$f.olean" >> actual.log 2>&1; then
      cat actual.log
      exit 1
    fi
  done
  if grep -E 'sorryAx|error:|warning:' actual.log; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' actual.log)" -eq 18
)
diff -u expected.log "$out/actual.log"
python3 -B finite.py > "$out/finite.log"
diff -u finite.log "$out/finite.log"
cat "$out/actual.log" "$out/finite.log"
