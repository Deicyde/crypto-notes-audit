import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! A squared Cauchy bound for the unnormalized mode sums. The state
matrices can have missing row mass. No column bound is assumed. -/
namespace Clock164.Energy
open Finset

variable {F Q : Type} [Fintype F] [Fintype Q]

/-- The sum of squares along any substochastic row is at most one. -/
theorem row (p : Q → ℝ) (nn : ∀ w, 0 ≤ p w) (mass : ∑ w, p w ≤ 1) :
    ∑ w, p w ^ 2 ≤ 1 := by
  have pos : 0 ≤ ∑ w, p w := sum_nonneg fun w _ => nn w
  exact (sum_sq_le_sq_sum_of_nonneg (fun w _ => nn w)).trans
    ((pow_le_pow_left₀ pos mass 2).trans_eq (one_pow _))

/-- Apply Parseval separately at every ordered pair. For the second
window take p i to be the matrix power at exponent i+1. -/
theorem from_parseval (h : ℕ) (p : ℕ → Q → Q → ℝ) (x : F → Q → Q → ℝ)
    (nn : ∀ i < h, ∀ u w, 0 ≤ p i u w)
    (mass : ∀ i < h, ∀ u, ∑ w, p i u w ≤ 1)
    (parseval : ∀ u w, ∑ k, x k u w ^ 2 =
      (Fintype.card F : ℝ) * ∑ i ∈ range h, p i u w ^ 2) :
    ∑ k, ∑ u, ∑ w, x k u w ^ 2 ≤
      (Fintype.card F : ℝ) * h * Fintype.card Q := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _u : Q, (Fintype.card F : ℝ) * h := by
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm]
      simp_rw [parseval]
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ _i ∈ range h, (1 : ℝ) := sum_le_sum fun i hi =>
          row (p i u) (nn i (mem_range.mp hi) u) (mass i (mem_range.mp hi) u)
        _ = _ := by simp
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The intermediate state w is summed out before taking the bound.
The repeated endpoint in each of the two energies costs one factor A. -/
theorem cauchy (x y : F → Q → Q → ℝ) :
    (∑ k, ∑ u, ∑ v, ∑ w, x k u w * y k w v)^2 ≤
      ((Fintype.card Q : ℝ) * ∑ k, ∑ u, ∑ w, x k u w ^ 2) *
      ((Fintype.card Q : ℝ) * ∑ k, ∑ w, ∑ v, y k w v ^ 2) := by
  have bound := sum_mul_sq_le_sq_mul_sq (univ : Finset (F × Q × Q × Q))
    (fun z => x z.1 z.2.1 z.2.2.2) (fun z => y z.1 z.2.2.2 z.2.2.1)
  simp only [Fintype.sum_prod_type] at bound
  refine bound.trans_eq (congrArg₂ (· * ·) ?_ ?_)
  · simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  · simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact congrArg ((Fintype.card Q : ℝ) * ·) (sum_congr rfl fun _ _ => sum_comm)

theorem joint (h D L : ℕ) (window : D ≤ h*L) (x y : F → Q → Q → ℝ)
    (hx : ∑ k, ∑ u, ∑ w, x k u w ^ 2 ≤
      (Fintype.card F : ℝ) * h * Fintype.card Q)
    (hy : ∑ k, ∑ w, ∑ v, y k w v ^ 2 ≤
      (Fintype.card F : ℝ) * D * Fintype.card Q) :
    (∑ k, ∑ u, ∑ v, ∑ w, x k u w * y k w v)^2 ≤
      ((Fintype.card F : ℝ) * h * (Fintype.card Q : ℝ)^2)^2 * L := by
  have ha := Nat.cast_nonneg (α := ℝ) (Fintype.card Q)
  have hm := Nat.cast_nonneg (α := ℝ) (Fintype.card F)
  have hd : (D : ℝ) ≤ (h : ℝ) * L := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr window
  have byD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hm) ha
  have xbound := mul_le_mul_of_nonneg_left hx ha
  have ybound := mul_le_mul_of_nonneg_left (hy.trans byD) ha
  have ypos : 0 ≤ (Fintype.card Q : ℝ) * ∑ k, ∑ w, ∑ v, y k w v ^ 2 :=
    mul_nonneg ha (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  refine (cauchy x y).trans ((mul_le_mul xbound ybound ypos
    (mul_nonneg ha (mul_nonneg (mul_nonneg hm (Nat.cast_nonneg h)) ha))).trans_eq ?_)
  have normalize (a m r s : ℝ) :
      a * (m * r * a) * (a * (m * (r * s) * a)) = (m * r * a ^ 2) ^ 2 * s := by
    rw [sq, sq]
    ac_rfl
  exact normalize _ _ _ _

#print axioms row
#print axioms from_parseval
#print axioms cauchy
#print axioms joint

end Clock164.Energy
