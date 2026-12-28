import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- One elimination on a finite family of real-valued functions, over any ordered
   field. The domain X may itself be the set of failures of a conclusion. -/
theorem eliminateTerm {I X K : Type} [Fintype I] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : I → X → K) (c d : I → K)
    (pos : ∀ i, 0 < c i) (dep : ∀ x, ∑ i, d i * f i x = 0)
    (u : I) (hu : 0 < d u)
    (least : ∀ i, 0 < d i → c u / d u ≤ c i / d i) :
    let b := fun i => c i - (c u / d u) * d i
    (∀ i, 0 ≤ b i) ∧ b u = 0 ∧ (∀ x, ∑ i, b i * f i x = ∑ i, c i * f i x) := by
  dsimp only
  refine ⟨fun i => sub_nonneg.mpr ?_, ?_, fun x => ?_⟩
  · rcases lt_or_ge 0 (d i) with hi | hi
    · exact (le_div_iff₀ hi).mp (least i hi)
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (pos u).le hu.le) hi).trans (pos i).le
  · rw [div_mul_cancel₀ _ hu.ne', sub_self]
  · simp_rw [sub_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, dep, mul_zero, sub_zero]

#print axioms eliminateTerm
