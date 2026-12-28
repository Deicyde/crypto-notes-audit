import Std

namespace Note178Check

/-- Even the largest allowed bound for the action on parts is strictly
    smaller than the true order after allowing the full kernel. -/
theorem refuse {r c t D G K P : Nat}
    (count : G = K * P) (large : 2 ^ ((123 + 12 * c) * r) < G)
    (kernel : K ≤ (1307674368000 : Nat) ^ t)
    (few : t ≤ 3 * r) (guess : D ≤ 15) :
    D ^ (c * (t - 1)) < P := by
  have hK : K ≤ 2 ^ (123 * r) := calc
    K ≤ (1307674368000 : Nat) ^ t := kernel
    _ ≤ (2 ^ 41) ^ t := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (41 * t) := (Nat.pow_mul ..).symm
    _ ≤ 2 ^ (123 * r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP : D ^ (c * (t - 1)) ≤ 2 ^ (12 * c * r) := calc
    _ ≤ (2 ^ 4) ^ (c * (t - 1)) := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ (4 * (c * (t - 1))) := (Nat.pow_mul ..).symm
    _ ≤ 2 ^ (4 * (c * (3 * r))) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = 2 ^ (12 * c * r) := by
      rw [Nat.mul_left_comm c 3, ← Nat.mul_assoc 4 3, ← Nat.mul_assoc 12 c]
  apply Nat.lt_of_not_ge
  intro bound
  have contradiction := Nat.mul_le_mul hK (Nat.le_trans bound hP)
  rw [← count, ← Nat.pow_add, ← Nat.add_mul] at contradiction
  exact Nat.not_le_of_lt large contradiction

#print axioms refuse

end Note178Check
