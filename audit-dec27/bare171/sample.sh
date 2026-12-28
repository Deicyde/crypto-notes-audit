#!/bin/sh
set -eu
# Both paths are in the fresh checkout exported by replay.sh.
shared=$1
note=$2
echo 'import Two'
echo 'local notation "ℕ" => Nat'
sed -n '9,18p' "$shared/RandomCNF.lean"
echo 'end ProofSystems.RandomCNF'
echo 'end'
sed -n '13,21p' "$note/Definitions.lean"
echo 'end RandomFrege'
