#!/bin/sh
# Run with the pinned project's Lean 4.34.1 and its built auxiliary modules available.
set -eu
export LC_ALL=C
root=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in clean deadlines tower power_only endpoints residues; do
  python3 -B "$here/$name.py" > "$tmp/$name.log"
  diff -u "$here/$name.log" "$tmp/$name.log"
done
python3 -B "$here/widen.py" "$root" > "$tmp/Wide.lean"
python3 -B "$here/strict.py" "$root" > "$tmp/Strict.lean"
for name in Wide Strict; do
  case "$name" in
    Wide) log=wide ;;
    Strict) log=strict ;;
  esac
  if ! lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$tmp/$name.lean" > "$tmp/$log.log" 2>&1; then
    cat "$tmp/$log.log"
    exit 1
  fi
  diff -u "$here/$log.log" "$tmp/$log.log"
  cat "$tmp/$log.log"
done
