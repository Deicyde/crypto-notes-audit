import Std

/- The two-valued leaf, the shift at its root, and the final budget.
   M = 2^k. Multiplication and division are on natural numbers.
   Root weights are represented after the +2M offset. -/
namespace Leaf

def columnLow (k q : Nat) : Prop := q = 0 ∨ 2^k < q

theorem rootBit (k p q : Nat) (pos : 0 < p) (small : p < 2^k)
    (valid : q < 2 * 2^k) (low : columnLow k q) :
    (2 * 2^k - p).testBit k = true ∧ (2 * 2^k - q).testBit k = false := by
  have h : 0 < 2^k := Nat.pow_pos (by decide)
  have row : (2 * 2^k - p) / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, row]
  constructor
  · decide
  · rcases low with rfl | gt
    · have top : (2 * 2^k - 0) / 2^k = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [top]; decide
    · rw [Nat.div_eq_of_lt (by omega : 2 * 2^k - q < 2^k)]
      decide

/-- A law supported on the M-1 possible root labels cannot meet the
one-position bound unless the root is fixed. Here total is its positive
integer mass after clearing denominators. -/
theorem rootRequired (r M total : Nat) (few : M - 1 < r) (pos : 0 < total)
    (capSum : r * total ≤ (M - 1) * total) : False := by
  have := Nat.mul_lt_mul_of_pos_right few pos
  omega

/-- After the root is fixed, Safe.root would force equal potentials.
The triangle has disjoint row and column root ranges. -/
theorem unsafeRoot (k p q : Nat) (pos : 0 < p) (small : p < 2^k)
    (low : columnLow k q) : (q : Int) - (p : Int) ≠ 0 := by
  unfold columnLow at low
  omega

/-- In a root-only certificate, the empty shift does nothing. This is the
condition for the other subset, the singleton containing the root. -/
theorem rootShift (M p : Nat) (h : p < M) :
    (∃ t p' : Nat, 0 < t ∧ 1 ≤ p' ∧ p' < M ∧ p' + t = p) ↔ 2 ≤ p := by
  constructor
  · rintro ⟨t,p',ht,hp,_,eq⟩; omega
  · intro hp; exact ⟨1,p-1,by omega,by omega,by omega,by omega⟩

/-- A mandatory fixed zero blocks the singleton downward shift. -/
theorem zeroBlocks (p' t : Nat) (pos : 0 < t) : p' + t ≠ 0 := by omega

/-- Sum at most 2^(w-3) copies of the 2^(1-w) row allowance.
Clear denominators by multiplying by 4 * 2^w. -/
theorem totalLoss (w nodes : Nat) (hw : 3 ≤ w) (short : nodes ≤ 2^(w-3)) :
    4 * (nodes * 2) ≤ 2^w := by
  have eq : 2^w = 2^(w-3) * 8 := by
    calc
      _ = 2 ^ (w-3+3) := by rw [Nat.sub_add_cancel hw]
      _ = _ := by rw [Nat.pow_add]
  omega

#print axioms rootBit
#print axioms rootRequired
#print axioms unsafeRoot
#print axioms rootShift
#print axioms zeroBlocks
#print axioms totalLoss
end Leaf
