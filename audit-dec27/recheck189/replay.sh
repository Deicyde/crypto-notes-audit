#!/bin/sh
set -eu
cd "$(dirname "$0")"
sourceDir=${1:-../../v1-audit/189}
: "${LEAN_PATH:?Set LEAN_PATH to the pinned Mathlib and its dependencies}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
if [ "$#" -ge 2 ]; then
  python3 -I -B - "$2" <<'PY'
from pathlib import Path
import sys
path = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/CollatzGroup.lean'
src = (Path(sys.argv[1])/path).read_text(encoding='utf8')
here = Path('Lifts.lean').read_text(encoding='utf8')
for name in ('stored', 'Relations'):
    def extract(text):
        return text[text.index('def ' + name + ' '):].split('\n\n',1)[0]
    if extract(src) != extract(here):
        raise SystemExit('Definition mismatch: ' + name)
PY
fi
for file in Central Section Lifts; do
  dir=$sourceDir
  log="$dir/$file.log"
  if [ "$file" = Lifts ]; then dir=.; log=expected.log; fi
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$dir/$file.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$dir" -DautoImplicit=false \
        -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/$file.olean" "$dir/$file.lean" > "$out/$file" 2>&1; then
    cat "$out/$file"
    exit 1
  fi
  if grep -E 'sorryAx|warning:|error:' "$out/$file"; then exit 1; fi
  diff -u "$log" "$out/$file"
  cat "$out/$file"
done
python3 -I -B "$sourceDir/copies.py" > "$out/copies"
diff -u "$sourceDir/copies.log" "$out/copies"
cat "$out/copies"
