import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic

/- On each fixed index string, use the unit vectors along the accepted and
   rejected parts, in that order. All coordinates in this plane are real. -/
namespace Nested
variable {R : Type} [CommRing R]

def dot (x y : R × R) := x.1 * y.1 + x.2 * y.2

def localCut (x : R × R) : R × R := (x.1, 0)

def jointCut (x y : R × R) : R × R := (dot x y * x.1, dot x y * x.2)

def form (x y : R × R) := (dot x y)^2

theorem ordered (a b : R) (unit : a^2 + b^2 = 1) :
    localCut (jointCut (a,b) (a,b)) = (a,0) := by
  simp [localCut, jointCut, dot, ← pow_two, unit]

theorem reversed (a b : R) :
    jointCut (a,b) (localCut (a,b)) = (a^2 * a, a^2 * b) := by
  simp [localCut, jointCut, dot, pow_two]

/-- No scalar multiple of the initial block dominates the final one. -/
theorem escape [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (unit : a^2 + b^2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (c : R) :
    c * form (a,b) (-b,a) < form (localCut (jointCut (a,b) (a,b))) (-b,a) := by
  rw [ordered _ _ unit, show form (a,b) (-b,a) = 0 by unfold form dot; dsimp; ring, mul_zero]
  have nz : dot (a,0) (-b,a) ≠ 0 := by
    simpa [dot] using (mul_ne_zero ha (neg_ne_zero.mpr hb))
  exact sq_pos_of_ne_zero nz

/-- An input mask eliminates the difference up to the accepted weight. -/
theorem masked {V : Type} (T : R × R → V) (scale : R → V → V)
    (mask : ∀ x, T (localCut x) = T x)
    (hom : ∀ r x y, T (r*x,r*y) = scale r (T (x,y)))
    (a b : R) (unit : a^2 + b^2 = 1) :
    T (jointCut (a,b) (localCut (a,b))) =
      scale (a^2) (T (localCut (jointCut (a,b) (a,b)))) := by
  rw [reversed, hom, ordered _ _ unit]
  exact congrArg (scale (a^2)) (mask (a,b)).symm

#print axioms ordered
#print axioms reversed
#print axioms escape
#print axioms masked
end Nested
