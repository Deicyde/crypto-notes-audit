#!/bin/sh
set -eu
cd "$(dirname "$0")"
printf 'import Std\nimport Mathlib.Computability.RE\n'
for file in Criterion.lean Separation.lean Complete.lean Join.part; do
  sed '/^import /d' "$file"
  echo
done
