import Std

namespace Audit66

theorem allowance (m : Nat) (h : 2 ≤ m) : 4 * 4^m ≤ 8^m := by
  have h2 : 2^2 ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  calc
    4 * 4^m ≤ 2^m * 4^m := Nat.mul_le_mul_right _ h2
    _ = 8^m := by rw [← Nat.mul_pow]

theorem first : 8^1000 = 2^998 * (4 * 4^1000) := by decide +kernel

end Audit66

#print axioms Audit66.allowance
#print axioms Audit66.first
