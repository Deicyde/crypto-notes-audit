import Std

namespace DegreeCheck

/-- A degree-one application one layer deeper always pays for degree two,
    as long as the base of the power is at least two. -/
theorem one_layer (C q d B : Nat) (hq : 2 ≤ q)
    (h : C * q ^ (d + 2) < B) : C * 2 * q ^ (d + 1) < B := by
  have step := Nat.mul_le_mul_right (q^(d+1)) (Nat.mul_le_mul_left C hq)
  rw [Nat.mul_assoc C q, Nat.mul_comm q (q^(d+1)), ← Nat.pow_succ] at step
  exact Nat.lt_of_le_of_lt step h

/-- The strict comparison has a sharp one-layer gap at every such k,d. -/
theorem crossing (C k d r : Nat) (lo : C < 2 ^ r) (hi : 2 ^ r ≤ C * 2) :
    let t := 2^k
    let s := r + k*(d+1)
    C * t^(d+1) < 2^s ∧ 2^s ≤ C * 2 * t^(d+1) := by
  dsimp
  rw [Nat.pow_add 2 r (k * (d+1)), Nat.pow_mul 2 k (d+1)]
  exact ⟨Nat.mul_lt_mul_of_pos_right lo (Nat.pow_pos (Nat.two_pow_pos k)),
    Nat.mul_le_mul_right _ hi⟩

/-- A different choice of surplus or board exponent cannot evade the bound. -/
theorem maximal (a j s : Nat) (ha : 1 ≤ a)
    (size : (7*a*4^j)^6 ≤ (7*4^s)^6) : j ≤ s := by
  apply Nat.le_of_not_lt
  intro h
  have less : 4^s < 4^j := Nat.pow_lt_pow_right (by decide) h
  have h₁ : 7*4^s < 7*a*4^j := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left less (by decide))
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ha))
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left h₁ (by decide)) size

theorem no_larger_choice (C t d s a j u : Nat)
    (ha : 1 ≤ a) (ht : t ≤ u)
    (size : (7*a*4^j)^6 ≤ (7*4^s)^6) (fails : 2^s ≤ C*2*t^(d+1)) :
    ¬ C*2*u^(d+1) < 2^j :=
  Nat.not_lt_of_le (Nat.le_trans (Nat.pow_le_pow_right (by decide) (maximal a j s ha size))
    (Nat.le_trans fails (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))))

#print axioms one_layer
#print axioms crossing
#print axioms maximal
#print axioms no_larger_choice
end DegreeCheck
