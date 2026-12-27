import Std

/- The D = 4 plot. Compare squared ratios after removing the common
   factor c². At step n put a=t^n, b=t^(n+1) with 0<t<1. -/
namespace Audit207
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [OrderedRing R]

theorem modulus_four {eps : R} (h : 2*eps ≤ 1/32) :
    2*eps < 2*(2/3)*(3/16)^2 ∧ 2*eps < (1/4)*(3/8) := by
  grind

theorem odd_to_even {a b : R} (pos : 0 < a) (nonneg : 0 ≤ b) (smaller : b ≤ a) :
    1 + b^2 < (1+a)^2 := by
  have h := OrderedRing.mul_nonneg (show 0 ≤ a-b by grind) (show 0 ≤ a+b by grind)
  grind

theorem even_to_odd {a b : R} (pos : 0 < b) (small : a^2 ≤ b) :
    1 + a^2 < (1+b)^2 := by
  have h := OrderedRing.sq_nonneg (a := b)
  grind

#print axioms modulus_four
#print axioms odd_to_even
#print axioms even_to_odd
end Audit207
