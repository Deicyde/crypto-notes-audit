import Std

/- Note 177. The six counts are numbers of omitted ordinary rows
   with a zero at each of the six positions. The four Booleans record the
   retained special rows. See Weighted-rows.md for the reduction. -/

namespace WeightedRows

/-- At a position with r^5 - 1 ordinary zeros, at most r^5 zeros can remain.
If both special rows survive, at least one ordinary zero has to go. -/
theorem position (q removed : Nat) (a b : Bool)
    (cap : q - 1 - removed + a.toNat + b.toNat ≤ q) :
    a.toNat + b.toNat ≤ 1 + removed := by
  omega

/-- The full-row and one-position bounds are already inconsistent.
The budget includes every ordinary deletion, even a row with no zeros. -/
theorem impossible (a b c d : Bool) (ab ac ad bc bd cd lost : Nat)
    (pab : a.toNat + b.toNat ≤ 1 + ab)
    (pac : a.toNat + c.toNat ≤ 1 + ac)
    (pad : a.toNat + d.toNat ≤ 1 + ad)
    (pbc : b.toNat + c.toNat ≤ 1 + bc)
    (pbd : b.toNat + d.toNat ≤ 1 + bd)
    (pcd : c.toNat + d.toNat ≤ 1 + cd)
    (disjoint : ab + ac + ad + bc + bd + cd ≤ lost)
    (budget : lost + 2 ≤ a.toNat + b.toNat + c.toNat + d.toNat) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [Bool.toNat] at * <;> omega

#print axioms position
#print axioms impossible

end WeightedRows
