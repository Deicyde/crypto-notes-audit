#!/bin/sh
set -eu
cd "$(dirname "$0")"
src="$PWD"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B - <<'PY'
import hashlib
import pathlib
s = pathlib.Path("Messages.lean").read_bytes()
if hashlib.sha256(s).hexdigest() != "cc43080f6be53c42212940a18f193f63444c42cee99139be6698cb40048809d8":
    raise SystemExit("Messages.lean differs from the pinned source")
PY
test "$(grep '^import ' Cutoff.lean)" = "$(printf 'import Std\nimport Messages')"
cd "$out"
export LEAN_PATH="$out"
for mod in Messages Cutoff; do
  cp "$src/$mod.lean" .
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -o "$mod.olean" "$mod.lean" >>run.log 2>&1; then
    cat run.log; exit 1
  fi
done
if grep -E 'warning:|error:|sorryAx' run.log; then cat run.log; exit 1; fi
test "$(grep -Ec '^.Cutoff216\..*(depends on axioms:|does not depend on any axioms)' run.log)" -eq 13
diff -u "$src/expected.log" run.log
cat run.log
