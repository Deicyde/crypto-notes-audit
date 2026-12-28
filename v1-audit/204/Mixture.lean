import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace BucketSampler

/-- Rounding down the probability of the sum and putting the residual
    marginal into individual checks gives legal mixing probabilities. -/
theorem weights {α f lam μ u x δ : ℝ}
    (hu : 0 < u) (hα : 0 < α)
    (lower : 2*α ≤ x) (upper : x ≤ 5/32)
    (hf : x*(1-x) ≤ f) (hf' : f ≤ x)
    (nonneg : 0 ≤ lam) (down : lam*f ≤ α) (close : α ≤ (lam+δ)*f)
    (step : 0 ≤ δ) (budget : δ*x ≤ u/4) (fill : μ*u = α-lam*f) :
    0 ≤ μ ∧ lam+μ ≤ 1 ∧ lam*f + μ*u = α := by
  have base : (27/16)*α ≤ f := by
    have := mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr upper)
    nlinarith
  have a : 0 ≤ μ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ μ*u) hu
  have b : μ ≤ 1/4 := by
    apply le_of_mul_le_mul_right _ hu
    linarith [mul_le_mul_of_nonneg_left hf' step]
  have c : lam ≤ 16/27 := by
    apply le_of_mul_le_mul_right _ hα
    linarith [mul_le_mul_of_nonneg_left base nonneg]
  exact ⟨a, by linarith, by linarith⟩

/-- After rounding the list indices, the same coordinate marginal and
    the soundness from Theorem 7.2 hold for all allowed errors. -/
theorem sound {α ε f lam μ u a S T : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1) (ha : 0 ≤ a)
    (hα : 0 < α) (rare : 8*α ≤ ε)
    (hl : 0 ≤ lam) (hm : 0 ≤ μ) (hu : 0 ≤ u)
    (exactMarginal : lam*f+μ*u=α)
    (sum : (1-α^2)*(1-ε/2)^2*a*f ≤ S)
    (single : (1-α^2)*(1-ε/2)*a*u ≤ T) :
    (1-ε)*a*α ≤ lam*S+μ*T := by
  have a2 : α^2 ≤ ε^2/4 := by nlinarith
  have e2 : (1-ε/2)^2 ≤ 1 := by nlinarith
  have keep : 0 ≤ 1-α^2 := by nlinarith
  have margin : 1-ε ≤ (1-α^2)*(1-ε/2)^2 := by
    linarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg α)]
  have first : (1-α^2)*(1-ε/2)^2*a*u ≤ T := by
    apply le_trans _ single
    apply mul_le_mul_of_nonneg_right _ hu
    apply mul_le_mul_of_nonneg_right _ ha
    exact mul_le_mul_of_nonneg_left (by nlinarith) keep
  calc
    _ ≤ (1-α^2)*(1-ε/2)^2*a*α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right margin ha) hα.le
    _ = lam*((1-α^2)*(1-ε/2)^2*a*f) + μ*((1-α^2)*(1-ε/2)^2*a*u) := by
      rw [show (1-α^2)*(1-ε/2)^2*a*α = (1-α^2)*(1-ε/2)^2*a*(lam*f+μ*u) from
        congrArg (fun v => (1-α^2)*(1-ε/2)^2*a*v) exactMarginal.symm]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left sum hl) (mul_le_mul_of_nonneg_left first hm)
#print axioms weights
#print axioms sound
end BucketSampler
