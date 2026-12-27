import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- One coordinate of a completed segment, for one of the ten thresholds above −5.
p and q are the endpoint tails. The rᵢ are the paper's restricted two-input
sums, for PP, PQ (= QP), QQ. The actual step uses t' and the unrounded one u. -/
namespace RoundTransport
noncomputable section

def blend (p q t : ℝ) := (1-t)*p+t*q
def quad (a b c t : ℝ) := (1-t)^2*a + 2*t*(1-t)*b + t^2*c

theorem rounded_step {p q a b c r₀ r₁ r₂ t t' : ℝ} (ordered : p ≤ q)
    (first : blend p q a ≤ r₀) (mixed : blend p q b ≤ r₁) (last : blend p q c ≤ r₂)
    (lo : 0 ≤ t) (hi : t ≤ 1) (advance : t' ≤ quad a b c t) :
    blend p q t' ≤ quad r₀ r₁ r₂ t := by
  have left := mul_le_mul_of_nonneg_left first (sq_nonneg (1-t))
  have middle := mul_le_mul_of_nonneg_left mixed (mul_nonneg lo (sub_nonneg.2 hi))
  have right := mul_le_mul_of_nonneg_left last (sq_nonneg t)
  have step := mul_le_mul_of_nonneg_right advance (sub_nonneg.2 ordered)
  unfold blend at *
  unfold quad at *
  linarith only [left, middle, right, step]

/-- The last QQ check pays for both extra rounds at the final state. -/
theorem hold {p q c r₂ : ℝ} (ordered : p ≤ q) (beyond : 1 ≤ c)
    (last : blend p q c ≤ r₂) : q ≤ r₂ := by
  unfold blend at last
  linarith only [last, mul_nonneg (sub_nonneg.2 ordered) (sub_nonneg.2 beyond)]

/-- Filling only the bottom entry adds a nonnegative amount. -/
theorem fill {higher bottom d : ℝ} (cap : higher + bottom ≤ d) :
    bottom ≤ d - higher ∧ higher + (d - higher) = d := by
  constructor <;> linarith

#print axioms rounded_step
#print axioms hold
#print axioms fill
end
end RoundTransport
