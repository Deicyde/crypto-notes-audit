#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned Git checkout}" && pwd)
pub=$(CDPATH='' cd -- "${2:-$here/../..}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
base=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
cd "$out"
compile() {
  if grep -En '^[[:space:]]*axiom[[:space:]]|(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$1.lean"; then exit 1; fi
  elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true -o "$1.olean" "$1.lean"
}
mkdir -p Shared/ProofSystems Shared/Complexity/Definitions
for name in CNF Derivation Resolution ParityResolution; do
  path=Shared/ProofSystems/$name
  git -C "$repo" show "$pin:$base/$path.lean" > "$path.lean"
  compile "$path"
done
sh "$pub/audit-dec27/names174/tape.sh" "$repo" > Shared/Complexity/Definitions/Encoding.lean
compile Shared/Complexity/Definitions/Encoding
cp "$pub/v1-audit/174/Restrict.lean" .
compile Restrict > run.log
for name in Switch Easy Cost Tape Bits Profile; do
  cp "$here/$name.lean" .
  if ! compile "$name" >>run.log 2>&1; then cat run.log;exit 1;fi
done
if grep -E 'sorryAx|error:|warning:' run.log;then exit 1;fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' run.log)" -eq 52
diff -u "$here/expected.log" run.log
python3 -I -B "$here/check.py" >python.log
diff -u "$here/check.log" python.log
cat run.log python.log
