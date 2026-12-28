#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000172-circuit-bounds-hard-in-frege/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
case "${2:-std}" in
  std)
    python3 -B "$here/edge.py" > "$out/edge"
    diff -u "$here/expected-python.log" "$out/edge"
    python3 -B "$here/extract.py" "$repo" "$out/Replay.lean"
    file=Replay
    count=33
    expected="$here/expected.log"
    export LEAN_PATH="$out"
    ;;
  native)
    : "${LEAN_PATH:?Use lake env with the pinned modules already compiled}"
    cp "$here/Pin.lean" "$out/Pin.lean"
    file=Pin
    count=21
    expected="$here/native.log"
    export LEAN_PATH="$out:$LEAN_PATH"
    ;;
  *) echo "Pass std or native as second argument" >&2; exit 1 ;;
esac
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' "$out/$file.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -R "$out" "$out/$file.lean" > "$out/report" 2>&1; then
  cat "$out/report"; exit 1
fi
if grep -E 'sorryAx|warning:|error:' "$out/report"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/report")" -eq "$count"
diff -u "$expected" "$out/report"
cat "$out/report"
