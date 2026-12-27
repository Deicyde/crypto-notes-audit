import Std

/- Ordered-field checks of the two leading frequencies. No approximation
   to a trigonometric constant is built into these identities. -/
namespace Audit207
open Lean.Grind
variable {R : Type} [Field R]


def sq (x y : R) := x*x + y*y

theorem midpoint_gap (u v w z : R) :
    2 * (sq u v + sq w z) - sq (u+w) (v+z) = sq (u-w) (v-z) := by
  unfold sq
  grind

private theorem no_slack [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    {a b g x y M : R} (ha : a ≤ M) (hb : b ≤ M) (hg : 4*M ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 2*(a+b) - g = x+y) : x = 0 ∧ y = 0 := by
  grind

theorem midpoint_strict [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] (u v w z M : R) (left : sq u v ≤ M) (right : sq w z ≤ M)
    (high : 4*M ≤ sq (u+w) (v+z)) : u = w ∧ v = z := by
  have gap := midpoint_gap u v w z
  have hn := OrderedRing.sq_nonneg (a := u-w)
  have hn' := OrderedRing.sq_nonneg (a := v-z)
  have h0 := no_slack left right high hn hn' (by rw [gap]; unfold sq; grind)
  grind

theorem aligned (p q c t y : R) :
    sq (c + (p-q)*t) ((p+q)*y) + sq (c - (p-q)*t) (-(p+q)*y) =
      2 * (c*c + 4*p*q*y*y + (p-q)^2 * (t*t + y*y)) := by
  unfold sq
  grind

theorem pair_bound [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] (p q c t y M : R) (circle : t*t + y*y = 1)
    (ha : sq (c + (p-q)*t) ((p+q)*y) ≤ M)
    (hb : sq (c - (p-q)*t) (-(p+q)*y) ≤ M) :
    c*c + 4*p*q*y*y + (p-q)^2 ≤ M := by
  have h := aligned p q c t y
  rw [circle] at h
  grind

theorem balanced (p c t y : R) :
    sq (c + (p-p)*t) ((p+p)*y) = c*c + 4*p*p*y*y := by
  unfold sq
  grind

theorem shift_product (a b v : R) (n : Nat) :
    a*(1-v)^n * (b*(1+v)^n) = a*b*(1-v^2)^n := by
  induction n with
  | zero => grind
  | succ n ih =>
    have h : a * (1-v)^(n+1) * (b * (1+v)^(n+1)) =
        (a*(1-v)^n * (b*(1+v)^n)) * (1-v^2) := by
      rw [Semiring.pow_succ,Semiring.pow_succ]
      grind
    rw [h, ih, Semiring.pow_succ (1-v^2) n]
    grind

theorem tune (a b v : R) (ratio : (a+b) * v = a-b) :
    a * (1-v) = b * (1+v) := by
  grind

#print axioms midpoint_gap
#print axioms midpoint_strict
#print axioms aligned
#print axioms pair_bound
#print axioms balanced
#print axioms shift_product
#print axioms tune

end Audit207
