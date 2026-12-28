#!/bin/sh
set -eu
cat Pinned.lean > Check.lean
for f in Transfer Last Example; do
  sed '1d' "$f.lean" >> Check.lean
done
