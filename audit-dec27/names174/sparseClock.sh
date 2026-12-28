#!/bin/sh
set -eu
echo 'import Tape'
echo 'import Shared.Complexity.Definitions.TuringMachine'
git -C "$1" show 'a9d52cd52f439085d5bcb306a8c318cd258878e9:notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean' |
    sed -n '15,25p' | sed 's/ℕ/Nat/g'
echo 'end Complexity'
