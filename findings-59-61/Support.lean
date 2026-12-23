import Std

/- Independent integer lemmas for finding 59. k denotes κ and t denotes κb.
   These statements concern the numerical hypotheses of the proof. -/
namespace SupportCheck

/-- Every paper guess in the window remains in the window after clipping.
    top is D*, and t ≤ top because the empty derivative is nonzero. -/
theorem shift (d top t : Int) (hne : t ≤ top)
    (h : top - 2*t < d) (le : d ≤ top) :
    max (d - t) 0 ≤ top - t ∧ top - t < max (d - t) 0 + 2*t := by
  omega

/-- For the winning guess d, the degree of each differentiated monomial
    satisfies the paper's stricter test, even before taking any unions.
    n, w, r are the sizes of S' and W, and the durability of S'. -/
theorem winner (k t d n w r : Nat) (hk : 0 < k) (ht : k ≤ t)
    (best : n + r < 2*d + k) (size : d - t ≤ w) (durable : d - t ≤ r) :
    n - w ≤ 2*t + k - 1 ∧ n - w ≤ 3*t := by
  omega

/-- With t = κb, a surviving monomial at the top guess puts the
    winning durability d in the original paper window. -/
theorem in_window (k t d top n w r : Nat) (hk : 0 < k) (ht : k ≤ t)
    (best : n + r < 2*d + k) (size : top - t ≤ w) (sub : w ≤ n)
    (durable : top - t ≤ r) : top < d + 2*t := by
  omega

/-- At m = 70, the large term ties the durable one and forces the degree
    test to reject the empty derivative at b = 1. -/
theorem family (k : Nat) (hk : 2 ≤ k) :
    20*(3*k+1) ≤ k*70 ∧ 3*k < 3*k+1 ∧ 2*k+(k+1) = 3*k+1 ∧
    2*k < (k+1)+k ∧ k+1 ≤ 2*k := by
  omega

/-- For q = 2^κ, clearing denominators shows q²/(3q−2) > q/3. -/
theorem gap (q : Nat) (hq : 4 ≤ q) :
    0 < 3*q-2 ∧ q*(3*q-2) < 3*(q*q) := by
  constructor
  · omega
  · calc
      _ < q * (3*q) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = _ := by rw [Nat.mul_left_comm]

#print axioms shift
#print axioms winner
#print axioms in_window
#print axioms family
#print axioms gap
end SupportCheck
