import Std

/-! Note 203. Comparisons over F₅[u]/(u²−2), and the counting
argument on a putative support of at most three edges. -/

namespace ProjectiveIncidence

abbrev Pair := Nat × Nat

def mul (x y : Pair) : Pair :=
  ((x.1*y.1 + 2*x.2*y.2) % 5, (x.1*y.2 + x.2*y.1) % 5)

def pow (x : Pair) : Nat → Pair
  | 0 => (1,0)
  | n+1 => mul (pow x n) x

def oneSub (x : Pair) : Pair := ((6 - x.1) % 5, (5 - x.2) % 5)

def a : Pair := (1,2)
def b : Pair := (2,1)

theorem nonsquare_two : (List.range 5).all (fun x => x*x % 5 != 2) = true := by decide +kernel

def primitive (x : Pair) : Bool :=
  pow x 24 == (1,0) && pow x 12 == (4,0) && pow x 8 != (1,0)

theorem generators : primitive a = true ∧ primitive b = true := by decide +kernel

theorem norm_signs : pow (oneSub a) 12 = (4,0) ∧ pow (oneSub b) 12 = (1,0) := by decide +kernel

/-- A root of Z²⁴ = a has order 576, as does a root for b.
The F₂₅ Frobenius therefore has the following first return. -/
theorem first_return : 25 ^ 24 % 576 = 1 ∧
    (List.range 23).all (fun i => 25 ^ (i+1) % 576 != 1) = true := by decide +kernel

theorem extension_lengths (r : Nat) : 24 ∣ 24 * 2 ^ r ∧ 2 ∣ 24 * 2 ^ r := by
  constructor
  · exact Nat.dvd_mul_right _ _
  · exact Nat.dvd_trans (by decide : 2 ∣ 24) (Nat.dvd_mul_right _ _)

theorem pair_count (p : Nat) (h : 2*p = 24 * 24 * 2) : p = 576 := by omega

/-- c ordinary edges, x and y half-edges, l and r touched vertices.
Each touched vertex must see at least two selected edges. -/
theorem needs_two {c x y l r : Nat} (nonempty : 0 < c+x+y)
    (left : 2*l ≤ c+x) (right : 2*r ≤ c+y)
    (ltouch : c+x > 0 → l > 0) (rtouch : c+y > 0 → r > 0) :
    2 ≤ c+x+y := by omega

/-- If no two ordinary edges are parallel and no ordinary edge
joins the half-edges' vertices, every nonempty support uses four. -/
theorem needs_four {c x y l r : Nat} (nonempty : 0 < c+x+y)
    (lx : x ≤ 1) (ry : y ≤ 1) (left : 2*l ≤ c+x) (right : 2*r ≤ c+y)
    (ltouch : c+x > 0 → l > 0) (rtouch : c+y > 0 → r > 0)
    (simple : c ≤ l*r) (apart : x = 1 → y = 1 → l = 1 → r = 1 → c = 0) :
    4 ≤ c+x+y := by
  by_cases small : c+x+y ≤ 3
  · have few : c ≤ 1 := Nat.le_trans simple (Nat.mul_le_mul (by omega : l ≤ 1) (by omega : r ≤ 1))
    omega
  · omega

/-- Numerators at denominator 625 for the two uses of Theorem 1.1. -/
theorem bounds : (24 - 10)^2 = 196 ∧ ((25: Int)-24)*(25-24-10) = -9 ∧
    (11-10)^2 = 1 ∧ (25-11)*(25-11-10) = 56 := by decide +kernel

#print axioms nonsquare_two
#print axioms generators
#print axioms norm_signs
#print axioms first_return
#print axioms extension_lengths
#print axioms pair_count
#print axioms needs_two
#print axioms needs_four
#print axioms bounds
end ProjectiveIncidence
