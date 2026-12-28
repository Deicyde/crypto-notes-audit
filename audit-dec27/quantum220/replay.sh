#!/bin/sh
set -eu
src=$(cd "${1:?Pass a crypto-notes Git checkout containing the pinned commit}" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use the pinned project Mathlib build}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sh assemble.sh "$src" > "$out/Quantum220.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|implemented_by|extern|run_tac)([^[:alnum:]_]|$)' "$out/Quantum220.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true "$out/Quantum220.lean" > "$out/actual.log" 2>&1; then
    cat "$out/actual.log"
    exit 1
fi
if grep -E 'sorryAx|uses .*sorry|warning:|error:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 16
diff -u expected.log "$out/actual.log"
cat "$out/actual.log"
