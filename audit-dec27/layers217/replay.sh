#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000217-hypercube-slicing-lower-bound notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$here/Counts.lean" "$tmp/Counts.lean"
python3 -B "$here/extract.py" "$repo" "$tmp/Prune.lean"
export LEAN_PATH="$tmp"
for file in "$tmp/Counts.lean" "$tmp/Prune.lean"; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' "$file"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -R "$tmp" "$file" >> "$tmp/report" 2>&1; then
    cat "$tmp/report"; exit 1
  fi
done
if grep -E 'sorryAx|warning:|error:' "$tmp/report"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$tmp/report")" -eq 19
diff -u "$here/expected.log" "$tmp/report"
cat "$tmp/report"
python3 -B "$here/check.py" > "$tmp/python-log"
diff -u "$here/expected-python.log" "$tmp/python-log"
