import Std

/-!
Note 199, Theorem 10.1. These are denominator-free inequalities over
a linearly ordered commutative ring. The probability estimates and the
finite-grid construction are separate arguments in Review.md.
-/

namespace Menu199
open Std Lean.Grind

variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

private theorem cancel {a b c : K} (pos : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left hlt pos
    grind

/-- E is the second moment, V the variance, p the failure probability.
Use the original Cantelli denominator before bounding V/E. -/
theorem cantelli {E V p η : K} (positive : 0 < E) (prob : p ≤ 1)
    (tail : p*(E + 3*V) ≤ 4*V) (variance : 4*V ≤ η*E) :
    (4 + 3*η)*p ≤ 4*η := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left variance (show 0 ≤ 4 - 3*p by grind)
  apply cancel positive
  grind

/-- The saved error is at least 3η²/7 for every 0 < η ≤ 1. -/
theorem margin {p η : K} (positive : 0 < η) (one : η ≤ 1)
    (h : (4 + 3*η)*p ≤ 4*η) : 7*p + 3*η*η ≤ 7*η := by
  have sq := OrderedRing.mul_pos positive positive
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left one (show 0 ≤ η*η by grind)
  apply cancel (show 0 < 4 + 3*η by grind)
  grind

/-- After a grid error of η²/4 there is still slack of 5η²/28. -/
theorem transfer {p η r : K} (h : 7*p + 3*η*η ≤ 7*η)
    (grid : 4*r ≤ 4*p + η*η) : 28*r + 5*η*η ≤ 28*η := by
  grind

#print axioms Menu199.cantelli
#print axioms Menu199.margin
#print axioms Menu199.transfer
end Menu199
