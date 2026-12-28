#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned source checkout}" && pwd)
out=${2:?Pass an empty directory for the six grouped dependencies}
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000142-four-sphere-recognition-undecidable/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Build the original modules listed by bundle.py and run under lake env}"
test -d "$out" && test -z "$(ls -A "$out")" || exit 1
export LEAN_PATH="$out:$LEAN_PATH"
for name in Start142 Slides142 Spin142 Poly142 Hom142 End142;do
  python3 -I -B "$here/bundle.py" "$src" "$name" >"$out/$name.lean"
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" --tstack=65536 -DmaxHeartbeats=1600000 \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true \
    -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1; then
    cat "$out/$name.log" >&2
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|error[:(]|warning:' "$out/$name.log";then exit 1;fi
  printf 'Verified %s\n' "$name"
done
