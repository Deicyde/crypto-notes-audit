#!/bin/sh
set -eu
src=$(cd "$1" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?run under lake env in the note 17 project}"
older="${2:-../../audit-dec27/unit163}"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B "$older/extract.py" "$src" /dev/null > "$d/Combined.lean"
cat Width.lean >> "$d/Combined.lean"
lean +leanprover/lean4:v4.34.1 -R "$d" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$d/Combined.lean"
