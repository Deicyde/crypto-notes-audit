#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass a checkout of the pinned crypto-notes revision}" && pwd)
test "$(git -C "$repo" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
git -C "$repo" diff --quiet HEAD -- "$shared/Shared/ProofSystems/CNF.lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/Shared/ProofSystems"
export LEAN_PATH="$out"
cd "$out"
compile() {
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dlinter.all=false -Dpp.fullNames=true -o "$1.olean" "$1.lean"
}
cp "$repo/$shared/Shared/ProofSystems/CNF.lean" Shared/ProofSystems/CNF.lean
compile Shared/ProofSystems/CNF
for name in Pair Padding Upstream; do
  cp "$root/$name.lean" .
  echo "Checking $name" >> run.log
  if ! compile "$name" >> run.log 2>&1; then cat run.log; exit 1; fi
done
cat run.log
if grep -Eq 'sorryAx|uses .*sorry|error[:(]' run.log; then exit 1; fi
diff -u "$root/expected.log" run.log
