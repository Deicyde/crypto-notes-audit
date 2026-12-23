#!/bin/sh
# Compile a temporary copy of the paper in draft mode. No PDF is written.
set -eu
export LC_ALL=C
src=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
note=notes/000018-pke-from-three-xors/tex
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git --no-replace-objects -C "$src" archive "$pin" "$note" > "$work/tex.tar"
cd "$work"
git init -q
tar -xf tex.tar
git apply --check "$here/scope.patch"
git apply "$here/scope.patch"
git apply --check --reverse "$here/scope.patch"
cd "$note"
export openin_any=p openout_any=p
for n in 1 2 3; do
  pdflatex -no-shell-escape -draftmode -halt-on-error -interaction=nonstopmode main.tex > "run$n.txt" 2>&1 || {
    tail -24 "run$n.txt"
    exit 1
  }
done
python3 - <<'PY'
from pathlib import Path
import re
aux = Path("main.aux").read_text()
for key, number in (("thm:engine", "29.11"), ("prop:levels", "29.12")):
    prefix = r"\newlabel{pke-from-three-xors:uniform:" + key + "}{{" + number + "}"
    if prefix not in aux:
        raise SystemExit("Missing or renumbered label " + key)
    print("Label", key, "kept number", number)
log = Path("main.log").read_text()
if "There were undefined references" in log or re.search(r"Reference .* undefined", log):
    raise SystemExit("Unresolved references")
print("Patched Note 18 passed three pdfLaTeX draft runs with no unresolved references.")
PY
