import Std

/- The integer parts of the shorter argument for Note 209. The three
   parameters r, s and m count tested scales, extra observations per
   scale and the original total number of rounds, respectively. -/
namespace PrefixAudit

-- At all times after the prefix the time term alone passes every
-- candidate test with a nonempty derivative union.
theorem later_automatic (d k b s D c : Nat)
    (hd : d ≤ k*s) (hb : b < s) (limit : D ≤ d+k*b)
    (later : 2*s < c) : D ≤ k*(c-1) := by
  have order := Nat.mul_le_mul_left k (show s+b ≤ c-1 by omega)
  rw [Nat.mul_add] at order
  omega

-- Choosing s = max(1, ceil(d/k)) satisfies both sides of the budget.
theorem ceiling_room (d k r s : Nat) (low : 20*d ≤ k*r)
    (rounded : d ≤ k*s) (minimal : s = 1 ∨ k*(s-1) < d) :
    d ≤ k*s ∧ 20*s ≤ r+20 := by
  refine ⟨rounded, ?_⟩
  rcases minimal with h|h
  · omega
  · have small : k*(20*(s-1)) < k*r := by
      rw [show k*(20*(s-1)) = 20*(k*(s-1)) by grind]
      omega
    have := Nat.lt_of_mul_lt_mul_left small
    omega

theorem first_half (m r s : Nat) (large : 16 ≤ m) (half : r = (m+1)/2)
    (short : 20*s ≤ r+20) :
    r+2*s ≤ m ∧ 64*(24*m+27) ≤ 3300*r := by omega

theorem one_scale (m : Nat) (few : m < 16) : 7*(24*m+27) < 3300 := by omega

-- Compare the new terminal summand with the first summand at index s.
theorem last_cost (d k s : Nat) (small : d ≤ k*s) : 3*d ≤ 9*k*s := by
  rw [Nat.mul_assoc]
  omega

#print axioms later_automatic
#print axioms ceiling_room
#print axioms first_half
#print axioms one_scale
#print axioms last_cost
end PrefixAudit
