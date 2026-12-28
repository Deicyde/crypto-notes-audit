#!/bin/sh
set -eu
root=$1
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
src=notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle
echo 'import Forrelation.Oracle.Machines'
echo 'import Forrelation.Oracle.Tables'
git -C "$root" show "$pin:$src/Diagonalization.lean" | sed -n '16,37p'
git -C "$root" show "$pin:$src/Classes.lean" | sed -n '16,18p'
echo 'end Forrelation'
echo 'end'
