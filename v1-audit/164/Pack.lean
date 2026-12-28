import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Count sign functions on which one predictor has positive correlation.
   Normalize signs by the square root of the size of the input space. -/
open Finset
open scoped RealInnerProductSpace

namespace BasisAudit

theorem packing {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (x : ι → E) (g : E) (η α : ℝ)
    (pos : 0 < η) (ha : 0 ≤ α) (gap : 2 * α ≤ η^2)
    (unit : ∀ i, ⟪x i, x i⟫ ≤ 1)
    (cross : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ α)
    (norm : ‖g‖ ≤ 1) (corr : ∀ i, η ≤ ⟪g, x i⟫) :
    (Fintype.card ι : ℝ) * η^2 ≤ 2 := by
  classical
  let m : ℝ := Fintype.card ι
  let s := ∑ i, x i
  have hm : 0 ≤ m := by unfold m; positivity
  have row (i : ι) : ⟪x i, s⟫ ≤ 1 + m * α := by
    unfold s
    rw [inner_sum]
    calc
      _ ≤ ∑ j : ι, ((if j = i then (1 : ℝ) else 0) + α) := by
        apply sum_le_sum
        intro j _
        split
        · subst j
          exact (unit i).trans (le_add_of_nonneg_right ha)
        · rename_i eq
          rw [zero_add]
          exact cross i j (Ne.symm eq)
      _ = _ := by simp [sum_add_distrib, m]
  have upper : ‖s‖^2 ≤ m * (1 + m * α) := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      _ = ∑ i, ⟪x i, s⟫ := sum_inner _ _ _
      _ ≤ ∑ _i : ι, (1 + m * α) := sum_le_sum fun i _ => row i
      _ = _ := by simp [m]; ring
  have lower : m * η ≤ ‖s‖ := by
    calc
      _ = ∑ _i : ι, η := by simp [m]
      _ ≤ ∑ i, ⟪g, x i⟫ := sum_le_sum fun i _ => corr i
      _ = ⟪g, s⟫ := (inner_sum _ _ _).symm
      _ ≤ ‖g‖ * ‖s‖ := real_inner_le_norm _ _
      _ ≤ ‖s‖ := mul_le_of_le_one_left (norm_nonneg _) norm
  change m * η^2 ≤ 2
  rcases hm.eq_or_lt with h | h
  · rw [← h, zero_mul]
    norm_num
  apply le_of_mul_le_mul_left _ h
  have hsq := pow_le_pow_left₀ (mul_nonneg hm pos.le) lower 2
  nlinarith only [hsq, upper, mul_le_mul_of_nonneg_left gap (sq_nonneg m)]

#print axioms packing
end BasisAudit
