#!/bin/sh
# Run in the pinned Lake environment with the upstream modules built.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for name in check cover crossings gates; do
  python3 -B "$here/$name.py" > "$tmp/$name.log"
  diff -u "$here/$name.log" "$tmp/$name.log"
done
for mod in Locality Applications Affine; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R "$here" -o "$tmp/$mod.olean" "$here/$mod.lean"
done > "$tmp/lean.log" 2>&1 || { cat "$tmp/lean.log"; exit 1; }
diff -u "$here/lean.log" "$tmp/lean.log"
cat "$tmp/check.log" "$tmp/cover.log" "$tmp/crossings.log" "$tmp/gates.log" "$tmp/lean.log"
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -R "$here" -o "$tmp/Span.olean" "$here/Span.lean" > "$tmp/span.log" 2>&1 || { cat "$tmp/span.log"; exit 1; }
diff -u "$here/span.log" "$tmp/span.log"
cat "$tmp/span.log"
