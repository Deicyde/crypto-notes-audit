#!/usr/bin/env bash
# Use a trusted checkout of the revision specified in README.md.
set -euo pipefail
export LC_ALL=C
src=$(cd "${1:?Pass the path to anthropics/crypto-notes}/notes/000216-cubic-bisection-tree-bound/code" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/paper216.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
cp "$src"/{sums.c,clusters.c,tables.h,check.py,patterns.py,rule.py} "$out/"
cd "$out"
"${CC:-gcc}" -O3 -march=native sums.c -o sums
"${CC:-gcc}" -O3 -march=native clusters.c -o clusters
python3 -B -u check.py ./sums ./clusters > paper.log
diff -u "$src/expected-output.txt" paper.log
cat paper.log
