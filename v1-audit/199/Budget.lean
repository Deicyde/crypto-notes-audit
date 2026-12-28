import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

namespace Audit199

/-- The truncation calculation. The spectral error is paid at variance b,
while the surviving term still uses the uniform variance bound 1/4. -/
theorem keep_mass {b θ δ p e o w mass : ℝ} (ht : 0 < θ)
    (htot : θ ≤ p + e + o + w) (hp : p ≤ θ / 4) (ho : o ≤ θ / 4)
    (he : e ^ 2 ≤ 4 * δ * b) (hd : 64 * δ * b = θ ^ 2)
    (hw : w ^ 2 ≤ mass / 4) :
    θ ^ 2 / 4 ≤ mass := by
  have small : e ≤ θ / 4 := by
    by_contra! large
    nlinarith [mul_pos (sub_pos.mpr large) (show 0 < e + θ / 4 by linarith)]
  have left : θ / 4 ≤ w := by linarith
  nlinarith [sq_nonneg (w - θ / 4)]

/-- Convert j variance drops into a bound for both sides of the walk. -/
theorem walk {a b r t m j : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (ht : 0 < t) (hm : 0 ≤ m)
    (h : j * ((a*b)^6 / (2048 * t * (r^2 * (a*b)^2 / (64*b))^2)) ≤ b) :
    2 * j * (m + 1) ≤ t * r^4 * (m + 1) / (a^2 * b^3) := by
  have cross : 2 * j * (a^2 * b^3) ≤ t * r^4 := by
    have aux : (a*b)^6 / (2048 * t * (r^2 * (a*b)^2 / (64*b))^2) =
        2 * a^2 * b^4 / (t * r^4) := by field_simp; ring
    rw [aux, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    apply (mul_le_mul_iff_left₀ hb).mp
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right cross (show 0 ≤ m + 1 by positivity)]

theorem shrink {a b η : ℝ} (he : 0 < η) (hb : η ≤ b) (h : b ≤ a) :
    η * (a+b)^2 ≤ 4 * a^2 * b := by
  have ha : 0 ≤ a := by linarith
  have hs : (a+b)^2 ≤ 4*a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*a+b by linarith)]
  calc
    _ ≤ b * (a+b)^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ ≤ b * (4*a^2) := mul_le_mul_of_nonneg_left hs (by linarith)
    _ = _ := by ring

/-- Price c represents the number of new coordinates times r²η/(1152 n). -/
theorem progress {s u η c : ℝ} (he : 0 < η) (hs : 2*η ≤ s) (hu : 0 ≤ u)
    (dec : u ≤ s) (hc : 0 ≤ c) (cost : 9*c*s^2 ≤ 4*(s-u)) :
    c ≤ 1/(u+η) - 1/(s+η) := by
  have hs0 : 0 < s := by linarith
  have h : (u+η)*(s+η) ≤ 9*s^2/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr dec) (show 0 ≤ s+η by positivity),
      mul_nonneg (show 0 ≤ s/2-η by linarith) (show 0 ≤ 5*s/2+η by positivity)]
  rw [div_sub_div _ _ (by positivity : u+η ≠ 0) (by positivity : s+η ≠ 0),
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hc]

theorem single {a b η r n u : ℝ} (he : 0 < η) (hb : η ≤ b) (h : b ≤ a)
    (hr : 0 < r) (hn : 0 < n) (hu : 0 ≤ u)
    (step : r^2 * a^2 * b / (128*n) ≤ a+b-u) :
    r^2 * η / (1152*n) ≤ 1/(u+η) - 1/(a+b+η) := by
  have ha : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have gain : 0 ≤ r^2 * a^2 * b / (128*n) := by positivity
  apply progress he (by linarith) hu (by linarith only [gain, step]) (by positivity)
  rw [div_le_iff₀ (by positivity)] at step
  field_simp
  linarith [mul_le_mul_of_nonneg_left (shrink he hb h) (sq_nonneg r)]

theorem team {a b η r n u q : ℝ} (he : 0 < η) (hb : η ≤ b) (h : b ≤ a)
    (hr : 0 < r) (hn : 0 < n) (hu : 0 ≤ u) (hq : 0 ≤ q) (budget : q * r^2 ≤ n)
    (prob : a+b ≤ 1) (step : a*b/2 ≤ a+b-u) :
    q * r^2 * η / (1152*n) ≤ 1/(u+η) - 1/(a+b+η) := by
  have ha : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  apply progress he (by linarith) hu (by nlinarith) (by positivity)
  have h1 : η * (a+b)^2 ≤ 2*a*b := by
    have h2 : (a+b)^2 ≤ 2*a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 he.le]
  have h3 := mul_le_mul_of_nonneg_right budget (show 0 ≤ η * (a+b)^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left h1 hn.le
  have h5 := mul_le_mul_of_nonneg_left step hn.le
  field_simp
  linarith [show 0 ≤ n*a*b by positivity]

/-- Along a finite list of gains, potential differences telescope. -/
theorem charge (price : ℝ) (steps : List (ℝ × ℝ)) (v : ℝ)
    (h : ∀ x ∈ steps, x.1 * price ≤ x.2) (hv : (steps.map Prod.snd).sum ≤ v) :
    (steps.map Prod.fst).sum * price ≤ v := by
  refine le_trans ?_ hv
  clear hv
  induction steps with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem final_bound {q n η r : ℝ} (hn : 0 < n) (he : 0 < η) (hr : 0 < r)
    (bound : q * (r^2 * η / (1152*n)) ≤ 1/η) :
    q ≤ 1152*n / (r^2 * η^2) := by
  field_simp at bound ⊢
  linarith

#print axioms charge
#print axioms final_bound
#print axioms keep_mass
#print axioms walk
#print axioms shrink
#print axioms progress
#print axioms single
#print axioms team
end Audit199
