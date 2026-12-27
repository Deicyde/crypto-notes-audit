#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Selection.lean >"$out"
diff -u Selection.log "$out"
echo 'All five selection checks matched the recorded results.'
if [ "$#" -eq 1 ]; then
  bash ../main-theorems/replay.sh "$1"
fi
