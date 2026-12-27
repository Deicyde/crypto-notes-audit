import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Exact arithmetic for the diagram at frequency 1/3, D = 4.
   The sign sums are grouped by weight modulo three. -/
namespace Arch
open Real

def score (x y z : ℤ) : ℤ := x^2 + y^2 + z^2 - x*y - y*z - z*x

theorem three (x y z : ℤ) (hx : -3 ≤ x ∧ x ≤ 3)
    (hy : -3 ≤ y ∧ y ≤ 3) (hz : -2 ≤ z ∧ z ≤ 2) : score x y z ≤ 31 := by
  unfold score
  have bounds := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
  have bounds' := mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)
  have bounds'' := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)
  rcases le_total (x+y) 0 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1),
      mul_nonneg (sub_nonneg.mpr hz.2) (neg_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),
      mul_nonneg (sub_nonneg.mpr hz.1) h]

theorem four (x y z : ℤ) (hx : -5 ≤ x ∧ x ≤ 5)
    (hy : -5 ≤ y ∧ y ≤ 5) (hz : -6 ≤ z ∧ z ≤ 6) : score x y z ≤ 121 := by
  unfold score
  have bounds := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
  have bounds' := mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)
  have bounds'' := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)
  rcases le_total (x+y) 0 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1),
      mul_nonneg (sub_nonneg.mpr hz.2) (neg_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),
      mul_nonneg (sub_nonneg.mpr hz.1) h]

/-- Sum of the signs of σᵢ + σ₃ in one residue class. -/
def signs (n i r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), if k % 3 = r then
    (n.choose k : ℤ) * (-1 : ℤ)^(k.choose i + k.choose 3) else 0

theorem attain :
    (signs 3 1 1, signs 3 1 2, signs 3 1 0) = (-3, 3, 2) ∧
    score (-3) 3 2 = 31 ∧
    (signs 4 2 0, signs 4 2 1, signs 4 2 2) = (5, 5, -6) ∧
    score 5 5 (-6) = 121 := by decide

theorem crosses :
    (3 : ℝ)/4 < cos (π/12)^2 ∧ cos (π/12)^2 * (31/64) < 121/256 := by
  have d := Real.cos_two_mul (π/12)
  rw [show 2 * (π/12) = π/6 by ring, Real.cos_pi_div_six] at d
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have lo := Real.sqrt_nonneg 3
  have hi : √3 ≤ 7/4 := by nlinarith [sq_nonneg (√3 - 7/4)]
  constructor <;> nlinarith

#print axioms three
#print axioms four
#print axioms attain
#print axioms crosses
end Arch
