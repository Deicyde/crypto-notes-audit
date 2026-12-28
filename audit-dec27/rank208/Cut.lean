import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A necessary distance inequality at every excluded Boolean table.
In codimension one, the parity-signed total of the matrix table is zero.
A scalar table fails the degree bound in every field precisely when its
integer signed total is ±1. Subtracting that table times the identity gives
a signed sum of full rank, in any characteristic.

Written consequence of the distance inequality, for R > 0. The normalized
ranks form a point t of the unit cube. Start with the R equally weighted
Boolean tables [rank > i] for 0 ≤ i < R. To eliminate an excluded table y
of mass a, the total of (h-1) times the masses of all tables z at Hamming
distance h ≥ 2 from y is at least a, since the average distance is ≥ 1.
Replace mass λ of such a z and (h-1)λ of y by mass λ at each of the h
neighbors of y obtained by flipping one differing bit. This preserves t
and total mass. Each neighbor has even signed total and so is allowed over
some field. Use as much of each z as needed until y is removed. No excluded
table is introduced. Repeat over the finite list of excluded tables. This
proves membership in the convex hull allowing different fields per table,
without claiming a uniform R-term expression in positive characteristic. -/

namespace Rank208.Cut
open Finset
variable {K : Type*} [Field K] {R : ℕ} {X : Type*} [Fintype X]
abbrev Mat (K : Type*) (R : ℕ) := Matrix (Fin R) (Fin R) K

private theorem plus (A B : Mat K R) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add, Matrix.rank, Matrix.rank]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem opp (A : Mat K R) : (-A).rank = A.rank := by
  have le (B : Mat K R) : (-B).rank ≤ B.rank := by
    simpa only [neg_mul, one_mul] using Matrix.rank_mul_le_right (-1 : Mat K R) B
  exact (le A).antisymm (by simpa only [neg_neg] using le (-A))

theorem complement (A : Mat K R) (idem : A * A = A) :
    (1 - A).rank = R - A.rank := by
  have zero : (1-A) * A = 0 := by rw [sub_mul, one_mul, idem, sub_self]
  have upper := Matrix.rank_add_rank_le_card_of_mul_eq_zero zero
  have lower := plus (1-A) A
  rw [sub_add_cancel, Matrix.rank_one, Fintype.card_fin] at lower
  rw [Fintype.card_fin] at upper
  omega

def alt {G : Type*} [AddCommGroup G] (p : X → Bool) (f : X → G) : G :=
  ∑ x, if p x then -f x else f x

def bias (p y : X → Bool) : ℤ := alt p (fun x => ((y x).toNat : ℤ))

def loss (r : X → ℕ) (size : ℕ) (y : X → Bool) : ℕ :=
  ∑ x, if y x then size - r x else r x

theorem distance (p y : X → Bool) (P : X → Mat K R)
    (idem : ∀ x, P x * P x = P x) (zero : alt p P = 0)
    (excluded : bias p y = 1 ∨ bias p y = -1) :
    R ≤ loss (fun x => (P x).rank) R y := by
  let V : X → Mat K R := fun x => if y x then 1 else 0
  let E := fun x => V x - P x
  let A := fun x => if p x then -E x else E x
  have hV : alt p V = ((bias p y : ℤ) : Mat K R) := by
    unfold bias alt
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro x _
    cases p x <;> cases hy : y x <;> simp [V,hy]
  have sum : (∑ x, A x) = ((bias p y : ℤ) : Mat K R) := by
    rw [← hV, ← sub_zero (alt p V), ← zero]
    unfold alt
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold A E
    cases p x <;> simp [sub_eq_add_neg, add_comm]
  have rank : (∑ x, A x).rank = R := by
    rw [sum]
    rcases excluded with eq | eq <;> rw [eq] <;> simp [opp]
  have each (x : X) : (A x).rank = if y x then R - (P x).rank else (P x).rank := by
    have e : (E x).rank = if y x then R - (P x).rank else (P x).rank := by
      unfold E V
      split
      · exact complement _ (idem x)
      · rw [zero_sub, opp]
    unfold A
    split
    · rw [opp]; exact e
    · exact e
  calc
    R = (∑ x, A x).rank := rank.symm
    _ ≤ ∑ x, (A x).rank := Finset.le_sum_of_subadditive
      (Matrix.rank : Mat K R → ℕ) Matrix.rank_zero.le plus univ A
    _ = _ := sum_congr rfl fun x _ => each x

end Rank208.Cut

#print axioms Rank208.Cut.complement
#print axioms Rank208.Cut.distance
