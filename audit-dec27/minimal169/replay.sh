#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
python3 -I -B "$here/extract.py" "$src" > Extract.lean
for file in Tree Erase Width Extract Deny;do
  if test "$file" != Extract;then cp "$here/$file.lean" .;fi
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$file.lean"; then exit 1;fi
  case $file in
    Tree|Width|Extract) import=Std;;
    Erase) import=Tree;;
    Deny) import=Extract;;
  esac
  test "$(grep '^import ' "$file.lean")" = "import $import"
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
    -o "$file.olean" "$file.lean" >> run.log 2>&1;then cat run.log; exit 1;fi
done
if grep -E 'sorryAx|error:|warning:' run.log;then exit 1;fi
test "$(grep -Ec '^.Critical169\..*(depends on axioms:|does not depend on any axioms)' run.log)" -eq 25
diff -u "$here/expected.log" run.log
python3 -I -B "$here/check.py" > finite.log
diff -u "$here/check.log" finite.log
cat run.log finite.log
