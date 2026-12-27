import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite inequalities in the value-to-containment argument for Note 154.
   E indexes all priced edges. I indexes the edges of the small graph. -/
open Finset
noncomputable section
namespace Prices

variable {E I : Type} [Fintype E] [Fintype I]

def value (c x : E → ℝ) : ℝ := ∑ e, c e * x e

/-- The prices may be lowered independently by one on any chosen subset. -/
theorem optimal (w m c : E → ℝ) (same : ∑ e, w e = ∑ e, m e)
    (bits : ∀ e, m e = 0 ∨ m e = 1)
    (price : ∀ e, (w e = 1 ∧ c e ≤ 1) ∨ (w e = 0 ∧ 1 ≤ c e)) :
    value c w ≤ value c m := by
  have h : ∑ e, (c e - 1) * w e ≤ ∑ e, (c e - 1) * m e := by
    apply sum_le_sum
    intro e _
    rcases bits e with h | h <;> rcases price e with ⟨hw, hc⟩ | ⟨hw, hc⟩ <;>
      rw [hw, h] <;> linarith
  simp only [sub_mul, one_mul, sum_sub_distrib, same] at h
  unfold value
  linarith

/-- The same point controls all positive deviations, even if it has negative entries. -/
theorem excess (w x b : E → ℝ) (η δ : ℝ)
    (near : value b x ≤ value b w + η + δ)
    (tested : ∀ c : E → ℝ, (∀ e, c e = 0 ∨ c e = 1) →
      value (b - c) w - η ≤ value (b - c) x) :
    ∑ e, max (x e - w e) 0 ≤ 2 * η + δ := by
  let c : E → ℝ := fun e => if w e ≤ x e then 1 else 0
  have h := tested c (fun e => by dsimp [c]; split <;> simp)
  have eq : ∑ e, max (x e - w e) 0 = value c x - value c w := by
    unfold value
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    dsimp [c]
    split
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  rw [eq]
  simp only [value, Pi.sub_apply, sub_mul, sum_sub_distrib] at h near ⊢
  linarith

/-- Disjoint aggregation, with h the indicator of all unused edges. -/
theorem budget (p : I → E → ℝ) (h x w : E → ℝ) (B : ℝ)
    (hp : ∀ i e, 0 ≤ p i e) (hh : ∀ e, 0 ≤ h e)
    (separate : ∀ e, (∑ i, p i e) + h e ≤ 1) (outside : value h w = 0)
    (small : ∑ e, max (x e - w e) 0 ≤ B) :
    (∑ i, max (value (p i) x - value (p i) w) 0) + 2 * value h x ≤ 2 * B := by
  let a := fun e => max (x e - w e) 0
  have bound (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
      max (value c x - value c w) 0 ≤ value c a := by
    unfold value
    rw [← sum_sub_distrib]
    refine max_le (sum_le_sum fun e _ => ?_) (sum_nonneg fun e _ => mul_nonneg (hc e) (le_max_right _ _))
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hc e)
  have total : (∑ i, value (p i) a) + value h a ≤ B := by
    unfold value
    rw [sum_comm, ← sum_add_distrib]
    apply le_trans _ small
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul, ← add_mul]
    exact mul_le_of_le_one_left (le_max_right _ _) (separate e)
  have hp' := sum_le_sum (s := univ) fun i _ => bound (p i) (hp i)
  have hh' := (le_max_left _ _).trans (bound h hh)
  rw [outside] at hh'
  have hn : 0 ≤ ∑ i, max (value (p i) x - value (p i) w) 0 :=
    sum_nonneg fun i _ => le_max_right _ _
  linarith

theorem oddCut (S : Finset I) (u v z : I → ℝ) (f t η δ : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (cost : t - η ≤ (∑ i ∈ S, z i) + 2 * f)
    (allowance : (∑ i, u i) + 2 * f ≤ 4 * η + 2 * δ) :
    t - 5 * η - 2 * δ ≤ ∑ i ∈ S, (z i - u i + v i) := by
  have h : (∑ i ∈ S, u i) ≤ ∑ i, u i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hu i
  have j : 0 ≤ ∑ i ∈ S, v i := sum_nonneg fun i _ => hv i
  rw [sum_add_distrib, sum_sub_distrib]
  linarith

#print axioms optimal
#print axioms excess
#print axioms budget
#print axioms oddCut
end Prices
