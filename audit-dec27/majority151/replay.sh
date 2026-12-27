#!/bin/sh
set -eu
src=${1:?Pass the pinned anthropics/crypto-notes checkout}
src=$(cd "$src" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000151-majority-superquadratic-formulas/lean notes/000151-majority-superquadratic-formulas/tex
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Menu.lean; then exit 1; fi
def=Shared/Complexity/Definitions/Formula
base="$src/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
python3 - "$base/$def.lean" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
if sha256(Path(sys.argv[1]).read_bytes()).hexdigest() != '8ca6bdc98a8838e6040af7a6dd7bfa2b92941db5ff7481ed153fc5a5ef5e11a8':
    raise SystemExit("Expected the formula definition from a9d52cd")
PY
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/$(dirname "$def")"
(cd "$base" && lean +leanprover/lean4:v4.34.1 -j1 -o "$tmp/$def.olean" "$def.lean")
if ! LEAN_PATH="$tmp" lean +leanprover/lean4:v4.34.1 -j1 -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false Menu.lean >"$tmp/run.log" 2>&1; then
  cat "$tmp/run.log"
  exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$tmp/run.log"; then exit 1; fi
diff -u expected.log "$tmp/run.log"
cat "$tmp/run.log"
