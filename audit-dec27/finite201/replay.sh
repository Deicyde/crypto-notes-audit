#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Path to pinned crypto-notes}" && pwd)
audit=$(CDPATH='' cd -- "${2:-$here/../..}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
note=notes/000201-delsarte-lp-limit
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
git -C "$repo" diff --quiet "$pin" -- "$note/lean" "$note/tex" "$shared"
: "${LEAN_PATH:?Set LEAN_PATH to the built Mathlib 4.34.1 search path}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
check_source() {
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)([^[:alnum:]_]|$)' "$1"; then exit 1; fi
}
compile() {
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true "$4" -R "$1" -o "$out/$2.olean" "$1/$2.lean" > "$out/$3" 2>&1; then
      cat "$out/$3"
      exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|warning:|error:' "$out/$3"; then exit 1; fi
}
check_source "$audit/v1-audit/201/FiniteLP.lean"
if [ "${USE_CACHE:-0}" != 1 ]; then
  for m in Shared/Algebra/Hamming Shared/Algebra/Codes/Defs DelsarteLimit/Definitions DelsarteLimit/Statements; do
    case "$m" in
      Shared/*) src="$repo/$shared";;
      *) src="$repo/$note/lean";;
    esac
    mkdir -p "$out/$(dirname "$m")"
    compile "$src" "$m" upstream.log -Dlinter.all=false
  done
  compile "$audit/v1-audit/201" FiniteLP previous.log -Dlinter.all=false
  diff -u "$audit/v1-audit/201/FiniteLP.log" "$out/previous.log"
fi
check_source "$here/Transfer.lean"
compile "$here" Transfer run.log -Dpp.fullNames=true
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 9
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
