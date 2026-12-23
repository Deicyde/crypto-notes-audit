#!/bin/sh
set -eu
src=$(cd "${1:?Pass the path to a crypto-notes Git checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp ./*.lean.in make_check.py make_output_check.py "$build/"
python3 -B "$build/make_check.py" "$src"
python3 -B "$build/make_output_check.py" "$src"
for module in ProofSearch174 ProofOutput174; do
  cmp "$build/$module.lean" "$module.lean"
done
export LEAN_PATH="$build"
runlean() { lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DwarningAsError=true "$@"; }
git -C "$src" show "$pin:$shared/Shared/Complexity/Definitions/TuringMachine.lean" > "$build/TuringMachine.lean"
runlean -R "$build" -o "$build/TuringMachine.olean" "$build/TuringMachine.lean"
for module in ProofSearch174 ProofOutput174 RawTape; do
  runlean -R . -o "$build/$module.olean" "$module.lean" > "$build/$module.log" || { cat "$build/$module.log"; exit 1; }
  cmp "$build/$module.log" "$module.log"
  printf '%s passed and matched its recorded axiom log.\n' "$module"
done
