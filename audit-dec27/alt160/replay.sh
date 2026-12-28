#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Path to pinned crypto-notes}" && pwd)
audit=$(CDPATH='' cd -- "${2:-$here/../..}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000160-circuit-size-to-depth/lean \
  notes/000160-circuit-size-to-depth/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use the pinned project lake environment or prebuilt dependencies}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
check_source() {
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)([^[:alnum:]_]|$)' "$1"; then exit 1; fi
}
compile() {
  extra=
  if [ "$1" = PromiseUse ]; then extra=-Dlinter.all=false; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DwarningAsError=true $extra "$3" -R "$out" -o "$out/$1.olean" "$out/$1.lean" >> "$2" 2>&1; then
    cat "$2"
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|warning:|error:' "$2"; then exit 1; fi
}
if [ "${USE_CACHE:-0}" != 1 ]; then
  for m in SlotsMachine FreshPadding PairEnd TimedPad PaddedFormat DomainTrial DomainStage DomainBridge Thin OriginalShape Piece Combine Alternation PrintStrict StrictReduction StrictBound Scope UniversalFirst First Partial Sparse; do
    echo "Checking $m" >> "$out/previous.log"
    if [ -f "$audit/note-160-strict/$m.lean" ]; then
       cp "$audit/note-160-strict/$m.lean" "$out/"
    else
       cp "$audit/note-160-layout/$m.lean" "$out/"
    fi
    check_source "$out/$m.lean"
    compile "$m" "$out/previous.log" -Dlinter.all=false
  done
  diff -u "$audit/note-160-strict/expected.log" "$out/previous.log"
  cp "$audit/audit-dec27/strict160/PromiseUse.lean" "$out/"
  check_source "$out/PromiseUse.lean"
  compile PromiseUse "$out/promise.log" -Dpp.fullNames=true
  diff -u "$audit/audit-dec27/strict160/expected.log" "$out/promise.log"
fi
cp "$here/Legal.lean" "$out/"
check_source "$out/Legal.lean"
compile Legal "$out/run.log" -Dpp.fullNames=true
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 13
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
