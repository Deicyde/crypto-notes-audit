import Std

/-! Integer consequences of "short" and "word" in Speedup.lean and
"short", "room" and "word" in InMemory/Speedup.lean, note 165.
The upstream derivations of the hypotheses are not recompiled here. -/
namespace Fit
theorem library (n t m extra P w : Nat) (two : 2 ≤ t)
    (short : n + t + m + (t+1)*(t+1) + extra < P) (word : P ≤ 2^w) :
    t < 2^w ∧ n + m + 3 < 2^w := by
  have square : 3 * 3 ≤ (t+1)*(t+1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem inMemory (n t m extra P R w : Nat) (two : 2 ≤ t)
    (short : n + t + m + (t+1)*(t+1) + extra < P) (room : P*4 ≤ R)
    (word : R ≤ 2^w) : t < 2^w ∧ n + m ≤ 2^w := by
  have h := library n t m extra P w two short (by omega)
  omega

-- This happens for arbitrarily large inputs, too.  If n = 2^j for j ≥ 1
-- and w = j+1, n² is divisible by 2^w and the loaded value is zero.
theorem time_wraps (j : Nat) (pos : 1 ≤ j) :
    (BitVec.ofNat (j+1) ((2^j)^2)).toNat = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ j*2 by omega)
  rw [BitVec.toNat_ofNat, ← Nat.pow_mul, hk, Nat.pow_add, Nat.mul_mod_right]

#print axioms library
#print axioms inMemory
#print axioms time_wraps
end Fit
