import Std

/-! Saving s, fixed inverse lower bound L and excess exponent x.
The arithmetic does not use an announced value of the exponent w. -/
namespace Fixed183
open Std Lean.Grind
variable {A : Type} [CommRing A] [LE A] [LT A] [IsLinearOrder A]
  [LawfulOrderLT A] [OrderedRing A]

theorem direct {K w x s L : A} (small : K ≤ 8*L) (pos : 0 < s)
    (more : 0 < x) (close : 16*L*x ≤ s) :
    K*(w+x) - 2*s < K*w - s := by
  have := OrderedRing.mul_le_mul_of_nonneg_right small (show 0 ≤ x by grind)
  grind

theorem grouped {j r w x s : A} (big : 4 ≤ j*s) (hj : 4 ≤ j)
    (rr : 0 ≤ r) (rem : r ≤ 5) (ww : 2 ≤ w) (pos : 0 < s)
    (close : 64*x ≤ s) :
    21*(j*(2*(w+x)-2*s)+r) < (6*j+r)*(7*w-3*s) := by
  have cut := OrderedRing.mul_le_mul_of_nonneg_left close (show 0 ≤ j by grind)
  have wr := OrderedRing.mul_le_mul_of_nonneg_left ww rr
  have rsmall := OrderedRing.mul_le_mul_of_nonneg_right rem (show 0 ≤ s by grind)
  have jbig := OrderedRing.mul_le_mul_of_nonneg_right hj (show 0 ≤ s by grind)
  grind

/-- The crossover is a statement about natural clique sizes. -/
theorem partition (k L : Nat) (big : 24*L ≤ k) :
    4*L ≤ k/6 ∧ k%6 ≤ 5 ∧ 6*(k/6)+k%6 = k := by omega

/-- The common saving also pays for the graph and the logarithmic overhead. -/
theorem floors {K j r w x s : A} (k : 2 ≤ K) (groups : 1 ≤ j) (rr : 0 ≤ r)
    (ww : 2 ≤ w) (more : 0 < x) (small : 4*s ≤ 1) :
    2 ≤ j*(K*(w+x) - 2*s)+r := by
  have hK := OrderedRing.mul_le_mul_of_nonneg_right k (show 0 ≤ w+x by grind)
  have hj := OrderedRing.mul_le_mul_of_nonneg_right groups
    (show 0 ≤ K*(w+x) - 2*s by grind)
  grind

/-- Both the constant saving for 3K and the linear one for large k. -/
theorem both {j r w x s L : A} (many : 4*L ≤ j)
    (ll : 4 ≤ L) (size : 1 ≤ L*s) (rr : 0 ≤ r) (rem : r ≤ 5)
    (ww : 2 ≤ w) (pos : 0 < s) (more : 0 < x) (close : 16*L*x ≤ s) :
    21*(j*(2*(w+x)-2*s)+r) < (6*j+r)*(7*w-3*s) ∧
    3*(j*(2*(w+x)-2*s)+r) < (6*j+r)*w-3*s := by
  have jl := OrderedRing.mul_le_mul_of_nonneg_right many (show 0 ≤ s by grind)
  have xl := OrderedRing.mul_le_mul_of_nonneg_right ll (show 0 ≤ x by grind)
  have rs := OrderedRing.mul_le_mul_of_nonneg_right rr (show 0 ≤ s by grind)
  have js := OrderedRing.mul_le_mul_of_nonneg_right
    (show 16 ≤ j by grind) (show 0 ≤ s by grind)
  have g := grouped (j := j) (x := x) (by grind) (by grind) rr rem ww pos (by grind)
  grind

#print axioms partition
#print axioms floors
#print axioms both
#print axioms direct
#print axioms grouped
end Fixed183
