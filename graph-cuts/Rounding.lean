import Std

/- Arithmetic behind the cloud argument in Clouds.md.
   This file is independent of the upstream graph development. -/

namespace Note185

def stray (a b u : Nat) := u + min a b

theorem basic (a b : Nat) : 2 * min a b ≤ a * b ∨ (a = 1 ∧ b = 1) := by
  by_cases ha : 2 ≤ a
  · left
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_right a b)) (Nat.mul_le_mul_right b ha)
  by_cases hb : 2 ≤ b
  · left
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_left a b))
      (Nat.mul_comm 2 a ▸ Nat.mul_le_mul_left a hb)
  by_cases ha0 : a = 0
  · left
    simp [ha0]
  by_cases hb0 : b = 0
  · left
    simp [hb0]
  right
  omega

theorem strictCloud (a b u d delta : Nat) (size : a + b + u = d)
    (long : 4 ≤ d) (degree : 2 * delta + 2 ≤ d) (split : 0 < stray a b u) :
    d * stray a b u + (2 * delta) * stray a b u < d * (2 * u + a * b) := by
  rcases basic a b with ge | ⟨rfl,rfl⟩
  · have first := Nat.mul_lt_mul_of_pos_right (show 2 * delta < d by omega) split
    have enough := Nat.mul_le_mul_left d
      (show stray a b u + stray a b u ≤ 2 * u + a * b by unfold stray; omega)
    rw [Nat.mul_add] at enough
    omega
  · have small := Nat.mul_le_mul_right (u + 1) (show 2 * delta ≤ u by omega)
    have size' : d = u + 2 := by omega
    rw [size']
    simp only [stray, Nat.min_self, Nat.add_mul, Nat.mul_add, Nat.mul_one,
      Nat.mul_left_comm u 2] at small ⊢
    omega

theorem improve (d delta r flips inside links rounded final : Nat)
    (payment : d * r + (2 * delta) * r < d * inside)
    (imbalance : d * flips ≤ r) (portBound : rounded ≤ links + r)
    (flipBound : final ≤ rounded + (2 * delta) * flips) :
    final < inside + links := by
  have aux := Nat.mul_le_mul_left (2 * delta) imbalance
  rw [Nat.mul_left_comm] at aux
  have cost := Nat.mul_le_mul_left d (show final ≤ links + r + (2 * delta) * flips by omega)
  rw [Nat.mul_add, Nat.mul_add] at cost
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  rw [Nat.mul_add]
  omega

theorem gap (p q v b old : Nat) (nonempty : 0 < v) (strict : p * b < q * old) :
    p * (((p + 1) * v) * b + v) < q * (((p + 1) * v) * old + v) := by
  let m := (p + 1) * v
  have big : p * v < m := by unfold m; rw [Nat.add_mul, Nat.one_mul]; omega
  have multiplied := Nat.mul_le_mul_left m (show p * b + 1 ≤ q * old by omega)
  rw [Nat.mul_add, Nat.mul_one] at multiplied
  change p * (m * b + v) < q * (m * old + v)
  rw [Nat.mul_add, Nat.mul_add q, Nat.mul_left_comm p m, Nat.mul_left_comm q m]
  omega

#print axioms strictCloud
#print axioms improve
#print axioms gap

end Note185
