#!/bin/sh
# Extract the four source directories that Note 18 can see, into a new folder.
set -eu
export LC_ALL=C
if [ "$#" -ne 2 ]; then
  echo "Usage: sh prepare.sh SOURCE_CHECKOUT NEW_DIRECTORY" >&2
  exit 2
fi
src=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$2"
cd "$2"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
git --no-replace-objects -C "$src" archive -o "$PWD/source.tar" "$pin" \
    notes/000017-index-of-encryption-and-complexity-notes \
    notes/000018-pke-from-three-xors \
    notes/000053-pke-from-lpn-beyond-alekhnovich \
    notes/000068-pke-from-plain-minrank
tar -xf source.tar
rm source.tar
git init -q
if [ "$(uname -s)" = Darwin ]; then
  git apply --check "$here/macos-stack.patch"
  git apply "$here/macos-stack.patch"
fi
dir=notes/000017-index-of-encryption-and-complexity-notes/lean
for file in check.py tools/Replay.lean; do
  git --no-replace-objects -C "$src" show "$pin:$dir/$file" > pinned-file
  cmp pinned-file "$dir/$file"
done
rm pinned-file
echo "Prepared $pin with unchanged check.py and tools/Replay.lean."
