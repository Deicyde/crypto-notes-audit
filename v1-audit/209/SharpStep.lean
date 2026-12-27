import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace SharpStep

/- w and t are the original and expanded measures of the winning set.
   v and c refer to a competing superset. Each newly occupied fiber
   has relative mass at least 1/M. The paper maximum is p. -/
theorem bound {w t v c M s p : ℝ}
    (m : 1 ≤ M) (hp : 1 ≤ p) (hs : 0 ≤ s) (start : s ≤ t)
    (nested : t ≤ c) (cap : c ≤ 1) (old : t ≤ w*p)
    (fresh : c-t ≤ M*(v-w)) :
    c * (1 + (M-1)*s) ≤ M*v*p := by
  have p0 : 0 ≤ p := by linarith
  have m0 : 0 ≤ M := by linarith
  have cut : c*s ≤ t := by nlinarith only [start, mul_nonneg (sub_nonneg.mpr cap) hs]
  linarith only [mul_le_mul_of_nonneg_left cut (sub_nonneg.mpr m),
    mul_le_mul_of_nonneg_left old m0, mul_le_mul_of_nonneg_right fresh p0,
    mul_nonneg (sub_nonneg.mpr nested) (sub_nonneg.mpr hp)]

theorem attained {v M s : ℝ} (count : M*v = M*s + (1-s)) :
    1 + (M-1)*s = M*v := by linarith

/- The three auxiliary blocks force all four possible values of the restriction.
   h₁,h₂,h₃ are signed averages from activating one block at a point of value 1.
   h is the signed average after activating the blocks specified by a,b,c. -/
theorem force {u v x y z a b c : ℝ} (h₁ : u+x = 0) (h₂ : u+y = 0) (h₃ : u+z = 0)
    (h : v+a*x+b*y+c*z = 0) : v = (a+b+c)*u := by
  linarith only [h, congrArg (a * ·) h₁, congrArg (b * ·) h₂, congrArg (c * ·) h₃]

theorem degree (k : ℕ) (hk : 2 ≤ k) :
    3*k < 7*k/2 ∧ 7*k/2 < 5*k-1 ∧ 4*k < 5*k-1 ∧
    3*k-1 < 2*k+k ∧ 20*(7*k/2) ≤ 70*k ∧ 70*k < 20*(7*k/2+1) := by omega

end SharpStep
#print axioms SharpStep.bound
#print axioms SharpStep.attained
#print axioms SharpStep.force
#print axioms SharpStep.degree
