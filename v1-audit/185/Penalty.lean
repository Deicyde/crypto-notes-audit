import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

namespace CutPenalty

/-- Upper bound on the variance of the ratio of the signs at two origins. -/
theorem variance {d corr var eta : ℚ}
    (near : 1 - 4*d ≤ corr)
    (mix : corr ≤ 1 - var + eta*var)
    (positive : 0 ≤ var) (small : eta ≤ 1/2) : var ≤ 8*d := by
  linarith [mul_le_mul_of_nonneg_right small positive]

/-- All four original rejection probabilities after independently scattering the slots. -/
theorem failure {a c p t d bad miss v : ℚ}
    (affine : d ≤ a)
    (penalty : 22 + 11*bad ≤ 33*(c+2*d) + 88*(p+2*d))
    (trace : (miss - 11*bad)/2 ≤ t + 22*d)
    (weights : 512*v = 390*a + 33*c + 88*p + t) :
    22 + miss/2 + 126*d + 11*bad/2 ≤ 512*v := by
  linarith

/-- The possible saving on pairs beyond the mean term cannot pay for the errors. -/
theorem cost {v miss d bad correction : ℚ}
    (nonneg : 0 ≤ d) (invalid : 0 ≤ bad)
    (fails : 22 + miss/2 + 126*d + 11*bad/2 ≤ 512*v)
    (saving : correction ≤ (bad + 8*d)/2^66) :
    11/512 + miss/2048 + d/10 + bad/200 ≤ v/2 - correction := by
  linarith

/-- Ties are excluded when the squared mean is positive.
    Both the numerator and the denominator have been normalized. -/
theorem strict {C P m num den : ℚ} (positive : 0 < C) (bias : 0 < m)
    (coeff : 16*P < C) (cut : C - P*m ≤ num) (size : den ≤ 1 - m/16) :
    C * den < num := by
  linarith [mul_lt_mul_of_pos_right coeff bias, mul_le_mul_of_nonneg_left size positive.le]

#print axioms variance
#print axioms failure
#print axioms cost
#print axioms strict
end CutPenalty
