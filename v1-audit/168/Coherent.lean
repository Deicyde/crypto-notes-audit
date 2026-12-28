import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace Coherent
variable {M Z K : Type} [Fintype M] [Fintype Z] [Fintype K]

/-- Orthogonality of the possible replies bounds the total weight on
the modes which have the same sign under the whole reference family.
Multiplying each mode by its fixed sign lets us take this sign to be +1. -/
theorem reference [DecidableEq Z] (p : M → ℝ) (c : Z → M → ℝ) (R : Finset M)
    (nn : ∀ i, 0 ≤ p i) (fixed : ∀ z, ∀ i ∈ R, c z i = 1)
    (gram : ∀ z w, (∑ i, p i * c z i * c w i) = if z = w then 1 else 0) :
    (Fintype.card Z : ℝ)^2 * (∑ i ∈ R, p i) ≤ Fintype.card Z := by
  classical
  calc
    _ = ∑ i ∈ R, p i * (∑ z, c z i)^2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_congr rfl (fun z (_ : z ∈ univ) => fixed z i hi)]
      simp [mul_comm]
    _ ≤ ∑ i, p i * (∑ z, c z i)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (nn i) (sq_nonneg _)
    _ = ∑ z, ∑ w, ∑ i, p i * c z i * c w i := by
      simp_rw [sq, ← mul_assoc, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [gram]

/-- Rephasing the second sign by the requested target parity,
the weighted mismatch is determined by the Gram entry. -/
theorem mismatch [DecidableEq M] (w : M → ℝ) (unit : ∑ i, w i = 1) (d : Finset M) :
    (∑ i, w i * (1 - 2 * (if i ∈ d then 1 else 0))) = 1 - 2 * ∑ i ∈ d, w i := by
  classical
  simp_rw [mul_sub, mul_one, ← mul_assoc, mul_ite, mul_zero, mul_one]
  rw [sum_sub_distrib, unit, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, mul_comm]

/-- Equality of Gram entries forces equality of mismatch weights.
The reference can only change on R. -/
theorem transfer (p q : M → ℝ) (nn : ∀ i, 0 ≤ p i)
    (R D E : Finset M) (sub : D ⊆ R)
    (same : 1 - 2 * ∑ i ∈ D, p i = 1 - 2 * ∑ i ∈ E, q i) :
    (∑ i ∈ E, q i) ≤ ∑ i ∈ R, p i := by
  have b := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)
  linarith

/-- A cover by fewer mismatch events than distinct reference outputs
contradicts the two preceding bounds. -/
theorem cover (q : M → ℝ) (nn : ∀ i, 0 ≤ q i) (unit : ∑ i, q i = 1)
    (events : K → Finset M) (hits : ∀ i, ∃ k, i ∈ events k)
    (b N : ℝ) (large : (Fintype.card K : ℝ) < N) (refbound : N^2 * b ≤ N)
    (cost : ∀ k, (∑ i ∈ events k, q i) ≤ b) : False := by
  classical
  have one : (1 : ℝ) ≤ Fintype.card K * b := by
    calc
      1 = ∑ i, q i := unit.symm
      _ ≤ ∑ i, ∑ k, if i ∈ events k then q i else 0 := by
        refine sum_le_sum fun i _ => ?_
        obtain ⟨k,hk⟩ := hits i
        exact le_trans (by simp [hk] : q i ≤ if i ∈ events k then q i else 0)
          (single_le_sum (f := fun k => if i ∈ events k then q i else (0 : ℝ))
            (by intro j _; split <;> simp [nn]) (mem_univ k))
      _ = ∑ k, ∑ i ∈ events k, q i := by
        rw [sum_comm]
        simp [← sum_filter]
      _ ≤ ∑ _k : K, b := sum_le_sum fun k _ => cost k
      _ = _ := by simp
  have pos : 0 < N := lt_of_le_of_lt (by positivity) large
  have nb : N*b ≤ 1 := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith
  have kp : (0:ℝ) ≤ Fintype.card K := by positivity
  have bp : 0 < b := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos kp h]
  linarith [mul_lt_mul_of_pos_right large bp]

/-- Three disjoint sets of h-1 intentional errors detect any nonempty
mismatch set in the second block. -/
theorem detect (m a b c h : ℕ) (pos : 0 < m) (disj : a+b+c ≤ m) (hp : 0 < h) :
    h + 2*a ≤ m + (h-1) ∨ h + 2*b ≤ m + (h-1) ∨ h + 2*c ≤ m + (h-1) := by omega

/-- The three comparisons to a reference cannot all reproduce the
requested phases when the signs multiply to opposite values. -/
theorem quartet (a b c d : Bool) (cancel : (a ^^ b ^^ c ^^ d) = false) :
    a ≠ b ∨ a ≠ c ∨ a = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Position as in UniqueSinks.lean, lines 168-170. -/
def position : (d : ℕ) → List Bool → ℕ
  | d + 1, o :: σ => (if o then 2 ^ d else 1) + position d σ
  | _, _ => 0

theorem four_ranks :
    let r := fun σ => position 128 ([false, false, false] ++ σ)
    r [false,true] ^^^ r [true,false,true] ^^^ r [false,false] ^^^
      r [true,true,true,false,false] = 0 := by decide

#print axioms four_ranks
#print axioms reference
#print axioms mismatch
#print axioms transfer
#print axioms cover
#print axioms detect
#print axioms quartet
end Coherent
