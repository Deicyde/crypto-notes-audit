#!/bin/sh
# Run from any directory with Mathlib and its dependencies on LEAN_PATH.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "$1" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test -n "$LEAN_PATH"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
for f in Shared/Complexity/Definitions/DecisionTree Shared/Complexity/Boolean/DecisionTree \
    DepthHierarchy/Definitions/BoundedArithmetic DepthHierarchy/Arithmetic/Semantics \
    DepthHierarchy/Arithmetic/Standard DepthHierarchy/Arithmetic/Numbers
do
    case "$f" in
        Shared/*) base=notes/000017-index-of-encryption-and-complexity-notes/lean/shared ;;
        DepthHierarchy/*) base=notes/000173-frege-depth-hierarchy/lean ;;
    esac
    mkdir -p "$(dirname "$f")"
    git -C "$repo" show "$pin:$base/$f.lean" > "$f.lean"
    echo "Checking $f"
    lean -j1 -R "$out" -o "$f.olean" "$f.lean"
done
cp "$here/Cutoff.lean" .
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Cutoff.lean > actual.log || {
    cat actual.log
    exit 1
}
diff -u "$here/Cutoff.log" actual.log
cat actual.log
