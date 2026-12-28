import TrimArith

/- Elementary bounds used to compare the actual numbers of clauses at
every positive parameter. The arithmetic is independent of Lean's
implementation of finite cardinalities. -/
namespace ArithCheck173

def cap (a : ℕ) := 16 * a^2

theorem bounds {a : ℕ} (ha : 0 < a) :
    16 ≤ cap a ∧ a ≤ cap a ∧ 10*a*a+1 ≤ cap a ∧ 2 ≤ 10*a*a+1 := by
  unfold cap
  have pos : 0 < a^2 := Nat.pow_pos ha
  constructor
  · omega
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem initial_bound {a : ℕ} (ha : 0 < a) :
    a*a + a*(a+1) ≤ a + a*a*a + a*(a+2) ∧
    a + a*a*a + a*(a+2) ≤ (cap a)^6 := by
  have hu := (bounds ha).1
  have hau := (bounds ha).2.1
  constructor
  · nlinarith [Nat.le_mul_of_pos_right (a*a) ha]
  calc
    _ ≤ cap a + cap a * cap a * cap a + cap a * (cap a + 2) := by gcongr
    _ ≤ 5 * cap a ^ 3 := by
      have sq := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (cap a)
      have cu := Nat.pow_le_pow_right (show 0 < cap a by omega) (by decide : (2:ℕ) ≤ 3)
      nlinarith
    _ ≤ cap a ^ 3 * cap a ^ 3 := by
      apply Nat.mul_le_mul_right
      exact (by omega : 5 ≤ cap a).trans (Nat.le_self_pow (by decide) _)
    _ = _ := by ring

theorem lift_bound {V C q K U : ℕ} (hv : V ≤ C) (hc : 1 ≤ C)
    (hq : q ≤ U) (hK : K ≤ U) (hu : 16 ≤ U) :
    K*q + (V + 3*C)*q*2*K*(K+2) + (V + 3*C)*q*2*K*K*(K-1) +
      (V + 3*C)*q*K*K*q*2 + C*3*q*K*K*2 + C*K ≤ C*U^6 := by
  have hv' : V + 3*C ≤ 4*C := by omega
  have hk' : K+2 ≤ 2*U := by omega
  have hk'' : K-1 ≤ U := by omega
  have root : K*q ≤ C*U*U := Nat.mul_le_mul ((hK.trans (Nat.le_mul_of_pos_left U hc))) hq
  have u : 0 < U := by omega
  calc
    _ ≤ C*U*U + (4*C)*U*2*U*(2*U) + (4*C)*U*2*U*U*U +
        (4*C)*U*U*U*U*2 + C*3*U*U*2*U + C*U := by
          rw [show C*3*U*U*2*U = C*3*U*U*U*2 by ring]
          gcongr
    _ = C * (U^2 + 16*U^3 + 8*U^4 + 8*U^4 + 6*U^3 + U) := by ring
    _ ≤ C * (U^4 + 16*U^4 + 8*U^4 + 8*U^4 + 6*U^4 + U^4) := by
      have two := Nat.pow_le_pow_right u (by decide : (2:ℕ) ≤ 4)
      have three := Nat.pow_le_pow_right u (by decide : (3:ℕ) ≤ 4)
      have one := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) U
      exact Nat.mul_le_mul_left _ (by omega)
    _ = C * (40 * U^4) := by ring
    _ ≤ C * (U^2 * U^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
    _ = _ := by ring

theorem depth_margin (d : ℕ) : 6 * (d+2) + 1012 ≤ 1024^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih => rw [pow_succ 1024 (d+1)]; omega

#print axioms bounds
#print axioms initial_bound
#print axioms lift_bound
#print axioms depth_margin
end ArithCheck173
