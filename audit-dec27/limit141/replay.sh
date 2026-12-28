#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000141-simple-tractable-csp-algorithm/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env with the compiled pinned modules}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B "$here/assemble.py" "$repo" "$out"
for file in Covered Proof; do cmp "$here/$file.lean" "$out/$file.lean"; done
cp "$here/Glue.lean" "$here/Terminal.lean" "$here/BinaryRings.lean" "$out/"
sed -n '6,$p' "$here/../rings141/Projection.lean" > "$out/original-projection"
sed -n '5,54p' "$here/../rings141/Family.lean" > "$out/original-family"
sed -n '/^-- Begin Projection/,/^-- End Projection/p' "$out/BinaryRings.lean" | sed '1d;$d' > "$out/excerpt-projection"
sed -n '/^-- Begin Family/,/^-- End Family/p' "$out/BinaryRings.lean" | sed '1d;$d' > "$out/excerpt-family"
cmp "$out/original-projection" "$out/excerpt-projection"
cmp "$out/original-family" "$out/excerpt-family"
export LEAN_PATH="$out:$LEAN_PATH"
check_module() {
  if test -n "${SERIALIZER:-}"; then
    python3 -B "$SERIALIZER" "$@"
  else
    "$@"
  fi
}
for mod in Glue Terminal Covered Proof BinaryRings; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/$mod.lean"; then exit 1; fi
  if ! check_module elan run leanprover/lean4:v4.34.1 lean -j1 -DwarningAsError=true \
      -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
      -R "$out" -o "$out/$mod.olean" "$out/$mod.lean" >> "$out/run.log" 2>&1; then
    cat "$out/run.log"
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then cat "$out/run.log"; exit 1; fi
test "$(grep -Ec '^.TractableCSP.BinaryLimit\..*(depends on axioms:|does not depend on any axioms)' "$out/run.log")" -eq 25
test "$(grep -Ec '^.TractableCSP.Audit141\..*(depends on axioms:|does not depend on any axioms)' "$out/run.log")" -eq 6
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
