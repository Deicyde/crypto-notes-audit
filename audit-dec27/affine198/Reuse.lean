import Std

/-!
Specialize the named short-output construction to n=k=2^a.
For z ≥ 2 the ceiling of log₂ z is 1 + floor(log₂ (z−1)).
-/
namespace Affine198

def ceilLog (z : Nat) := (z-1).log2+1
def shortWidth (a : Nat) := 8 * 2^(a/28-ceilLog (8*(6*a))) * (6*a)

theorem rounding (v : Nat) : ceilLog (8*(6*(84*2^v))) = 12+v := by
  have pos := Nat.two_pow_pos v
  have h : (8*(6*(84*2^v))-1).log2 = 11+v := by
    have hn : 8*(6*(84*2^v))-1 ≠ 0 := by omega
    exact (Nat.log2_eq_iff hn).mpr (by
      rw [show 11+v+1 = 12+v by omega, Nat.pow_add 2 11 v, Nat.pow_add 2 12 v]
      omega)
  unfold ceilLog
  omega

theorem scaled (v : Nat) (large : 6 ≤ v) :
    64 * shortWidth (84*2^v) = 63 * 2^((84*2^v)/28) := by
  have size : 12 + v ≤ 84*2^v/28 := by have := Nat.lt_two_pow_self (n := v); omega
  unfold shortWidth
  rw [rounding]
  calc
    _ = 63 * (2^(12+v) * 2^(84*2^v/28 - (12+v))) := by
      rw [Nat.pow_add 2 12 v]
      generalize 2^(84*2^v/28 - (12+v)) = u
      generalize 2^v = w
      clear size large
      grind
    _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le size]

theorem residual (a m : Nat) (big : 1 ≤ a) (eq : a/28*28 = a)
    (scaledWidth : 64*m = 63*2^(a/28)) :
    2^a - 9*2^a/10 < m^28 := by
  have large := Nat.one_lt_two_pow (by omega : a ≠ 0)
  have comparison : 64^28*m^28 = 63^28*2^a := by
    rw [← Nat.mul_pow, scaledWidth, Nat.mul_pow, ← Nat.pow_mul, eq]
  have pos := Nat.two_pow_pos a
  have bigger : 2^a < 2*m^28 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 64^28)
    calc
      64^28*2^a < 2*63^28*2^a := Nat.mul_lt_mul_of_pos_right (by decide) pos
      _ = 64^28*(2*m^28) := by rw [Nat.mul_assoc 2, ← comparison, Nat.mul_left_comm]
  clear comparison scaledWidth eq big pos
  omega

/-- The dimension supplied by Theorem 9.1 for these bins is strictly
larger than the residual bound needed by IsAffineExtractor.lengthen. -/
theorem cannotReuse (v : Nat) (large : 6 ≤ v) :
    let a := 84*2^v
    1000 ≤ a ∧ 2^a - 9*2^a/10 < (shortWidth a)^28 := by
  have size := Nat.pow_le_pow_right (by decide : 0 < 2) large
  exact ⟨by omega, residual _ _ (by omega) (by omega) (scaled v large)⟩

#print axioms rounding
#print axioms scaled
#print axioms residual
#print axioms cannotReuse
end Affine198
