#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass a Git checkout at the pinned revision}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
git -C "$repo" diff --quiet "$pin" -- "$shared" notes/000197-two-source-extractors-negligible-error/lean
: "${LEAN_PATH:?Provide the compiled pinned project and Mathlib environment}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
sed -n '15,30p' "$repo/$shared/Shared/Probability/Entropy/Shearer.lean" | sed 's/exists_subset_largest/largest197/g' > "$out/one"
sed -n '18,35p' "$repo/$shared/Shared/Probability/Entropy/FlatSources.lean" | sed 's/exists_subset_largest/largest197/g;s/exists_flat_ex_le/top197/g' > "$out/two"
awk '/^theorem Finset.largest197/{n=15} n>0{print;n--}' "$here/Columns.lean" > "$out/copied1"
sed '1d' "$out/one" | cmp - "$out/copied1"
awk '/^theorem top197/{n=18} n>0{print;n--}' "$here/Columns.lean" | cmp - "$out/two"
for name in Lists Columns Bridge; do
  cp "$here/$name.lean" "$out/"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$out/$name.lean";then exit 1;fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true -o "$out/$name.olean" "$out/$name.lean" >> "$out/run.log" 2>&1; then cat "$out/run.log";exit 1;fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1;fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 16
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
