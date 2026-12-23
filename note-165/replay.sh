#!/bin/sh
# Use the Lake environment of the built upstream project, or set LEAN_PATH.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the path of the pinned crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet HEAD -- notes/000165-ram-nondeterministic-linear-time/lean notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env, or set LEAN_PATH to the pinned dependency build}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B "$root/assemble.py" "$repo" > "$out/Promise.lean"
cmp "$root/Promise.lean" "$out/Promise.lean"
echo 'Checking Promise' > "$out/result.log"
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false \
    -R "$out" -o "$out/Promise.olean" "$out/Promise.lean" >> "$out/result.log" 2>&1; then
    cat "$out/result.log"
    exit 1
fi
if ! sh "$root/fits/replay.sh" "$repo" >> "$out/result.log" 2>&1; then
    cat "$out/result.log"
    exit 1
fi
cat "$out/result.log"
if grep -Eq 'sorryAx|uses .*sorry|error:' "$out/result.log"; then exit 1; fi
diff -u "$root/expected.log" "$out/result.log"
