import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/- Two deterministic inequalities in the influence calculation. -/
namespace InfluenceProfiles

theorem chord {s t : ℕ} (h : s ≤ t) :
    (t : ℝ) * (2^s - 1) ≤ s * (2^t - 1) := by
  have step : (2:ℝ)^s - 1 ≤ s * 2^s := by
    rcases s with _ | u
    · simp
    · have hu : 0 ≤ (u:ℝ) := Nat.cast_nonneg u
      rw [Nat.cast_succ]
      linarith only [mul_nonneg hu (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (u+1))]
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have hp : (2:ℝ)^s ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
    rw [Nat.cast_succ, pow_succ]
    linarith only [step, ih, mul_le_mul_of_nonneg_left hp hs]

/-- Moving all touched tribes of two nations to one nation, if they fit,
cannot increase the product of the two lower probabilities. -/
theorem merge (p x y : ℝ) (hp : 0 ≤ p) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (1-p) * (1-p*(x*y)) ≤ (1-p*x) * (1-p*y) := by
  linarith only [mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

/-- The product formula on a nation obeys the sum bound when adding a tribe. -/
theorem loss (a b u v : ℝ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hu : 1-a ≤ u) (hv : 1-b ≤ v) :
    1-a*b ≤ u+v := by
  linarith only [hu, hv, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

#print axioms chord
#print axioms merge
#print axioms loss
end InfluenceProfiles
