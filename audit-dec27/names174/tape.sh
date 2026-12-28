#!/bin/sh
set -eu
# Extract the upstream serializer and the instances needed here.
# The unrelated order, sum, option, finite-set and binary cases are omitted.
cat <<'LEAN'
import Std
-- Stand-in for the one Mathlib list fact used in an injectivity proof.
private theorem list_inj {A B : Type} {f : A → B} (h : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      intro e
      obtain ⟨he,es⟩ := List.cons.inj e
      rw [h he, ih es]
LEAN
git -C "$1" show 'a9d52cd52f439085d5bcb306a8c318cd258878e9:notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean' |
    sed -n '15,67p;71,88p;98,100p;103,105p;121,122p' | sed 's/ℕ/Nat/g;s/List.map_injective_iff.2 enc_injective/list_inj enc_injective/'
echo 'end Complexity'
