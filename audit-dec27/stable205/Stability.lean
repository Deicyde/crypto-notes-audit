import Mathlib

/-! Quantitative checks on two different ways of comparing three-query trees. -/
noncomputable section
namespace Audit205.Stability

open Finset

variable {A : Type} [Fintype A]

def overlap (P Q : A → ℝ) : ℝ := ∑ a, min (P a) (Q a)

/-- At a row attaining the largest distance t, use the probability form of the
    fixed point equation. The two output terms can be bounded independently. -/
theorem row_bound {P Q F G X Y B : A → ℝ} {t d e : ℝ}
    (hp : ∀ a, 3 * P a = 8 * F a - 6 * B a + X a)
    (hq : ∀ a, 3 * Q a = 8 * G a - 6 * B a + Y a)
    (mass : ∑ a, B a = 1) (dist : overlap P Q = 1-t)
    (clean : 1-d ≤ overlap F G) (other : e ≤ overlap X Y) :
    3*t ≤ 8*d + 1 - e := by
  have le : ∑ a, (8 * min (F a) (G a) - 6 * B a + min (X a) (Y a)) ≤
      ∑ a, 3 * min (P a) (Q a) := by
    apply sum_le_sum
    intro a _
    rcases le_total (P a) (Q a) with h|h
    · rw [min_eq_left h]
      linarith [hp a, min_le_left (F a) (G a), min_le_left (X a) (Y a)]
    · rw [min_eq_right h]
      linarith [hq a, min_le_right (F a) (G a), min_le_right (X a) (Y a)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at le
  unfold overlap at clean other dist
  linarith

theorem common_tree {t d : ℝ} (ht : t ≤ 1)
    (h : 3*t ≤ 8*d + 1 - (1-d)*(1-t)^3) : (1-d)*t^2 ≤ 3*d := by
  apply le_of_mul_le_mul_left _ (show 0 < 3 - t by linarith)
  linarith

def cost (t : ℝ) : ℝ := t^2 / (3+t^2)

theorem least_change {t d : ℝ} (h : (1-d)*t^2 ≤ 3*d) : cost t ≤ d := by
  rw [cost, div_le_iff₀ (by positivity)]
  linarith

theorem sharp_change {t : ℝ} (z : 0 ≤ t) (o : t ≤ 1) :
    0 ≤ cost t ∧ cost t ≤ 1/4 ∧
      3*t = 8*cost t + 1 - (1-cost t)*(1-t)^3 := by
  unfold cost
  have h : 0 < 3+t^2 := by positivity
  refine ⟨by positivity, (div_le_iff₀ h).mpr (by nlinarith), ?_⟩
  field_simp
  ring

theorem correction {r : ℝ} (o : r ≤ 1) :
    3/4 ≤ 3/4*r^3 + 3*r^2*(1-r) ↔ 0 ≤ 3*r^2-r-1 := by
  have eq : 3/4*r^3 + 3*r^2*(1-r) - 3/4 = (3/4)*(1-r)*(3*r^2-r-1) := by ring
  rcases o.eq_or_lt with e|e
  · subst r
    norm_num
  · rw [← sub_nonneg, eq, mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < 3/4 * (1-r))]

/-- Cube sum of the common mass of a row, with no division or limit argument. -/
theorem cubic_mass {p : A → ℝ} {w : ℝ} (hn : ∀ i, 0 ≤ p i) (hw : 0 ≤ w)
    (mass : Fintype.card A * w ≤ ∑ i, p i) :
    Fintype.card A * w^3 ≤ ∑ i, p i ^ 3 := by
  have h : ∑ i, (3*w^2*p i - 2*w^3) ≤ ∑ i, p i^3 := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (sq_nonneg (p i - w)) (show 0 ≤ p i + 2*w by linarith [hn i])]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_left mass (sq_nonneg w)]

/-- Cubing avoids fractional exponents. Each distinct position contributes once
    to the probability of a consistent transcript, even when queried repeatedly. -/
theorem path_factor {p s b r : ℝ} (hr : 0 ≤ r) (ho : r ≤ 1) (hb : 0 ≤ b)
    (hs : b ≤ s) (mass : p^3 = s*r) (k : ℕ) (hk : k ≤ 3) :
    b^k * r^3 ≤ (p^k)^3 := by
  rw [show (p^k)^3 = (p^3)^k by rw [← pow_mul, ← pow_mul, Nat.mul_comm k], mass, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ hb hs k) (pow_le_pow_of_le_one hr ho hk)
    (pow_nonneg hr _) (pow_nonneg (hb.trans hs) _)

/-- The implicit upper bound on solution distance has a unique crossing. -/
theorem threshold {m t u : ℝ} (hm : 1 < m) (ht : t ≤ 1) (hu : 0 ≤ u)
    (bound : 3*t*m^2 ≤ m^2-(1-t)^3)
    (sharp : 3*u*m^2 = m^2-(1-u)^3) : t ≤ u := by
  by_contra! h
  have ut : 0 ≤ t := by linarith
  have b : (1-u)^2 + (1-u)*(1-t) + (1-t)^2 ≤ 3 := by
    nlinarith [mul_nonneg hu (show 0 ≤ 1-u by linarith),
      mul_nonneg ut (sub_nonneg.mpr ht), sq_nonneg (t-u)]
  have c : 0 < (t-u) * (3*m^2 - ((1-u)^2 + (1-u)*(1-t) + (1-t)^2)) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

/-- The equal-color construction has one exceptional symbol. On each other
    symbol, the consistent triple contributes exactly w³. -/
theorem witness {m w : ℝ} (hm : 1 < m) (hw : 0 ≤ w) (ub : w ≤ 1 / m)
    (root : 3*w-w^3 = 2/m) :
    0 ≤ 1-m*w ∧ 1-m*w ≤ 1 ∧
    3*(1-m*w)*m^2 = m^2 - (1-(1-m*w))^3 ∧
    3*(w+(1-m*w)) = 2/m + 1 - (m-1)*w^3 := by
  have mp : 0 < m := by linarith
  have h := (le_div_iff₀ mp).mp ub
  have hr := (eq_div_iff mp.ne').mp root
  refine ⟨by linarith, by nlinarith, ?_, ?_⟩
  · have z : (3*w-w^3)*m*m^2 = 2*m^2 := congrArg (fun x : ℝ => x*m^2) hr
    linarith
  · linarith

theorem spare_success {m : ℝ} (hm : 1 < m) :
    3/4 + 1/(4*m) - (3*m+1)/4 * (1/(m*(3*m+1))) = 3/4 := by
  have mp : 0 < m := by linarith
  have h : 0 < 3*m+1 := by positivity
  field_simp
  ring

#print axioms row_bound
#print axioms common_tree
#print axioms least_change
#print axioms sharp_change
#print axioms correction
#print axioms cubic_mass
#print axioms path_factor
#print axioms threshold
#print axioms witness
#print axioms spare_success
end Audit205.Stability
