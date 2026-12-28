import Std

namespace Overlap171

theorem bernoulli (h r : Nat) : (h-r)*h^r ≤ h*(h-1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have compare : (h-(r+1))*h ≤ (h-r)*(h-1) := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul, Nat.sub_mul, Nat.add_mul, Nat.one_mul]
      omega
    calc
      _ = ((h-(r+1))*h)*h^r := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((h-r)*(h-1))*h^r := Nat.mul_le_mul_right _ compare
      _ = ((h-r)*h^r)*(h-1) := by ac_rfl
      _ ≤ (h*(h-1)^r)*(h-1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- With H = 2^k ≥ 2, the inverse factor (1-1/H)^(-(H+1)) is at most 8. -/
theorem inverse_bound {H t : Nat} (even : H = t+t) (big : 2 ≤ H) :
    H^(H+1) ≤ 8*(H-1)^(H+1) := by
  have b := bernoulli H t
  rw [show H-t = t by omega] at b
  have half : H^t ≤ 2*(H-1)^t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
    refine Nat.le_trans b ?_
    rw [← Nat.mul_assoc, show t*2 = H by omega]
    exact Nat.le_refl _
  calc
    _ = H^t*H^t*H := by rw [← Nat.pow_add, ← even, Nat.pow_succ]
    _ ≤ (2*(H-1)^t)*(2*(H-1)^t)*(2*(H-1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul half half) (by omega)
    _ = 8*((H-1)^t*(H-1)^t*(H-1)) := by rw [show (8:Nat) = 2*2*2 by decide]; ac_rfl
    _ = _ := by rw [← Nat.pow_add, ← even, Nat.pow_succ]

/-- Clear denominators in the conditional second-moment exponent bound
R(H-1) / (2 H^3 (1-1/H)^(H+1)) ≤ 8/k for degree exponent zero. -/
theorem zero_degree_exponent {H t k R n : Nat} (even : H = t+t)
    (big : 2 ≤ H) (range : n ≤ 2*H) (degree : k*R ≤ n*H) :
    k*(R*(H-1)*H^(H+1)) ≤ 8*(2*H^3*(H-1)^(H+1)) := by
  calc
    _ = (k*R)*(H-1)*H^(H+1) := by ac_rfl
    _ ≤ ((2*H)*H)*H*(8*(H-1)^(H+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans degree (Nat.mul_le_mul_right _ range))
        (Nat.sub_le H 1)) (inverse_bound even big)
    _ = _ := by rw [show H^3 = H*H*H by rw [Nat.pow_succ, Nat.pow_two]]; ac_rfl

#print axioms bernoulli
#print axioms inverse_bound
#print axioms zero_degree_exponent

end Overlap171
