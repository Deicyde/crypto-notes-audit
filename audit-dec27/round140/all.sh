#!/bin/sh
set -eu
src=$(cd "${1:?Pass the pinned upstream checkout}" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for d in . upper grid joint;do
  sh "$d/replay.sh" "$src" > "$out/run.log" || { cat "$out/run.log"; exit 1; }
  diff -u "$d/verified.log" "$out/run.log"
  cat "$out/run.log"
done
