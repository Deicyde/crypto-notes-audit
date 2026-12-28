#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Give the crypto-notes checkout containing the pinned revision}" && pwd)
audit=$(CDPATH='' cd -- "${2:-$here/../..}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems
note=notes/000171-random-cnf-bounded-depth-frege/lean
toolchain=$(git -C "$src" show "$pin:$note/lean-toolchain")
test "$toolchain" = leanprover/lean4:v4.34.1
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
export LEAN_PATH="$temp"
cd "$temp"
mkdir -p Shared/ProofSystems/Frege Shared/ProofSystems/Derivation upstream
modules="CNF Derivation Frege FregeDepth FregeComplete Derivation/Basic Frege/Basic Frege/Depth Frege/Shoenfield"
for m in $modules; do
  git -C "$src" show "$pin:$shared/$m.lean" > "Shared/ProofSystems/$m.lean"
done
git -C "$src" show "$pin:$shared/RandomCNF.lean" > upstream/RandomCNF.lean
git -C "$src" show "$pin:$note/RandomFrege/Definitions.lean" > upstream/Definitions.lean
sh "$here/sample.sh" upstream upstream > SampleData.lean
cp "$audit/v1-audit/171/Depth.lean" .
for f in Local Pivot Invariant Bare Two Sample; do cp "$here/$f.lean" .; done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi

compile() {
  f=$1
  shift
  if ! elan run "$toolchain" lean -j1 --root="$temp" -DwarningAsError=true -Dpp.fullNames=true "$@" \
      -o "$f.olean" "$f.lean" > "$f.log" 2>&1; then cat "$f.log" >&2; exit 1; fi
  if grep -E 'sorryAx|warning:|error:' "$f.log"; then exit 1; fi
}
for m in $modules; do compile "Shared/ProofSystems/$m"; done
for m in Depth Local Pivot Invariant Bare Two SampleData Sample; do
  compile "$m" -DautoImplicit=false -DrelaxedAutoImplicit=false
done
diff -u "$audit/v1-audit/171/Depth.log" Depth.log
cat Local.log Pivot.log Invariant.log Bare.log Two.log SampleData.log Sample.log > run.log
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' run.log)" -eq 33
diff -u "$here/expected.log" run.log
cat run.log
