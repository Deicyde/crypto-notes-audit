#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
python3 -B "$here/extract.py" "$@"
for f in Lower Space Time Edge;do
    sed '/^import /d' "$here/$f.lean"
done
