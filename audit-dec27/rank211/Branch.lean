import Std

/-! Exact counts for the binary-input scalar map in note 211.
Take q = n+4 so that the estimates cover every field in Proposition 6.1.
The extra slots in a forced branch are ignored, giving equal weights. -/
namespace ScalarSplit

def bad (n : Nat) : Nat :=
  let q := n + 4
  q * (((n+3) * (q^2 + q + 1)) * q^4 + q^3)

def allSlots (n : Nat) : Nat := (2*n+7)*(n+4)^8

theorem normalise (n : Nat) : bad n = (n+4)^4 * ((n+3)*((n+4)^3+(n+4)^2+(n+4))+1) := by
  unfold bad
  grind

theorem lower (n : Nat) : allSlots n < 2*(n+4)*bad n := by
  have id : 2*(n+4)*bad n = allSlots n +
      (n+4)^5 * ((n+4)^2 * (n+3) + (n+3)^2 + 1) := by
    unfold bad allSlots
    grind
  rw [id]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))

theorem upper (n : Nat) : (n+4)*bad n < allSlots n := by
  have id : allSlots n = (n+4)*bad n + (n+3)*(n+4)^5*((n+4)^3 + 1) := by
    unfold bad allSlots
    grind
  rw [id]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega))

theorem rank (n : Nat) : (2*n+7)^2 < (n+4)^3 := by
  have id : (n+4)^3 = (2*n+7)^2 + (n*(n+4)^2+4*n+15) := by grind
  rw [id]
  omega

#print axioms normalise
#print axioms lower
#print axioms upper
#print axioms rank
end ScalarSplit
