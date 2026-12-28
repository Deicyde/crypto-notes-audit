import Std

namespace Bit139

/-- m directions, q choices of linear form per direction, t steps.
    P t counts walks arriving at one specified coloring. -/
theorem walk_bound (m q : Nat) (P : Nat → Nat) (base : P 0 ≤ 1)
    (step : ∀ t, 4 * P (t+1) ≤ 3 * (m*q) * P t + 8*q * (m*q)^t)
    (t : Nat) :
    m * 4^t * P t ≤ (m * 3^t + 8 * 4^t) * (m*q)^t := by
  induction t with
  | zero =>
    have := Nat.mul_le_mul_left m base
    simp at this ⊢
    omega
  | succ t ih =>
    calc
      _ = m * 4^t * (4*P (t+1)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ m * 4^t * (3 * (m*q) * P t + 8*q * (m*q)^t) :=
        Nat.mul_le_mul_left _ (step t)
      _ = 3 * (m*q) * (m*4^t*P t) + m*4^t*(8*q*(m*q)^t) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      _ ≤ 3 * (m*q) * ((m*3^t+8*4^t)*(m*q)^t) + m*4^t*(8*q*(m*q)^t) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = _ := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
        grind

/-- A row mask constant away from the selected row has even global
    parity only when its exceptional value agrees with the rest. -/
theorem mask_test (x y : Bool) (h : (x ^^ y) = false)
    (kill : x = false ∨ y = false) : x = false ∧ y = false := by
  cases x <;> cases y <;> simp_all

theorem off_diagonal (l z m : Nat) (directions : Nat) (few : z*l ≤ m)
    (possible : directions ≤ l) : directions*z ≤ m := by
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left z possible) few

#print axioms walk_bound
#print axioms mask_test
#print axioms off_diagonal
end Bit139
