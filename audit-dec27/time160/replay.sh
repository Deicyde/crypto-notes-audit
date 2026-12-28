#!/bin/sh
set -eu
cd "$(dirname "$0")"
source=$(CDPATH='' cd -- "${1:?Path to pinned source checkout}" && pwd)
: "${LEAN_PATH:?Provide the pinned SizeDepth dependencies via lake env}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$source" rev-parse HEAD)" = "$pin"
git -C "$source" diff --quiet "$pin" -- notes/000160-circuit-size-to-depth/lean \
  notes/000160-circuit-size-to-depth/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
prior=../../note-160-layout
cp "$prior/Effective.lean" "$prior/Constructor.lean" Time.lean Direct.lean "$temp/"
sed '1d; /^Checking Constructor$/,$d' "$prior/expected.log" >"$temp/previous"
sed '1,/^Checking Constructor$/d; /^Checking Processor$/,$d' "$prior/expected.log" >"$temp/constructor"
(
  cd "$temp"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' ./*.lean | grep -v -x '\./Constructor.lean:131:set_option maxHeartbeats 1000000 in'; then exit 1; fi
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Effective Constructor Time Direct; do
    set --
    case "$m" in
      Effective|Constructor) set -- -Dlinter.all=false ;;
    esac
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false "$@" -DwarningAsError=true -Dpp.fullNames=true \
      -o "$m.olean" "$m.lean" >"$m.out" 2>&1; then
      cat "$m.out" >&2
      exit 1
    fi
    if grep -E 'sorryAx|error:|warning:' "$m.out"; then exit 1; fi
  done
  diff -u previous Effective.out
  diff -u constructor Constructor.out
  cat Time.out Direct.out > both.out
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' both.out)" -eq 19
)
diff -u expected.log "$temp/both.out"
cat "$temp/both.out"
