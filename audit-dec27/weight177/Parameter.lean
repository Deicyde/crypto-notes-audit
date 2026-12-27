import Std

namespace Audit177

theorem exp_dominates {k : Nat} (large : 64 ≤ k) : k^10 < 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases big : 64 ≤ k
    case neg =>
      have eq : k = 63 := by omega
      subst k
      decide
    specialize ih big
    have cmp : 64 * (k+1) ≤ 65 * k := by omega
    have q := Nat.pow_le_pow_left cmp 10
    rw [Nat.mul_pow, Nat.mul_pow] at q
    have one : 65^10 ≤ 64^10 * 2 := by decide
    have two := Nat.le_trans q (Nat.mul_le_mul_right _ one)
    rw [Nat.mul_assoc (64^10), Nat.mul_comm 2 (k^10)] at two
    rw [Nat.pow_succ 2 k]
    exact Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left two (by decide))
      (Nat.mul_lt_mul_of_pos_right ih (by decide))

theorem n_bound {d w k : Nat} (big : 64 ≤ k) (far : 16*w ≤ k)
    (few : d ≤ 1 + (w+1)*(k+1)) : d + 2 ≤ k*k := by
  have p : w+1 ≤ k/2 := by omega
  have q : k+1 ≤ 2*(k-1) := by omega
  have c := Nat.mul_le_mul p q
  rw [← Nat.mul_assoc] at c
  have t : (k/2)*2 ≤ k := Nat.div_mul_le_self k 2
  have s := Nat.le_trans c (Nat.mul_le_mul_right _ t)
  have eq : k*(k-1)+k = k*k := by
    rw [← Nat.mul_succ, (by omega : (k-1).succ = k)]
  omega

theorem margin {r d k w lg : Nat}
    (wide : 4 ≤ w) (base : 2 ≤ lg) (bits : k = 8*w*lg)
    (alphabet : r = 160*(k+1)*w^2*lg*2^k)
    (few : d ≤ 1 + (w+1)*(k+1)) :
    d*(d*d)*((d+1)*(d+2)) < r ∧ d ≤ r ∧ 4*w+1 ≤ r := by
  have far : 16*w ≤ k := by
    have t := Nat.mul_le_mul_left (8*w) base
    omega
  have big : 64 ≤ k := by omega
  have many : 2^k ≤ r := by
    rw [alphabet]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by omega))) (by omega))
  have cub : d + 2 ≤ k*k := n_bound big far few
  have factor : d*(d*d)*((d+1)*(d+2)) ≤ k^10 := by
    have h : d ≤ k*k := by omega
    have q := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.mul_le_mul h h))
      (Nat.mul_le_mul (by omega : d+1 ≤ k*k) cub)
    have eq : (k*k)*((k*k)*(k*k))*((k*k)*(k*k)) = k^10 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    exact Nat.le_trans q (Nat.le_of_eq eq)
  have q := Nat.lt_of_lt_of_le (exp_dominates big) many
  have v : k*k ≤ k^10 := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have t : k ≤ k*k := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨Nat.lt_of_le_of_lt factor q, by omega, by omega⟩

#print axioms exp_dominates
#print axioms n_bound
#print axioms margin
end Audit177
