import Shared.LinearAlgebra.GrowthTactic

/-! Exact threshold for the wire count of the integer-list search problem
in note 187. The identification with its actual cost is in Endpoint.lean. -/

namespace ListWireBudget
open Filter

def wires (n : ℕ) : ℕ := n * (2 * n ^ 3).size + (1 + 3 * (n - 1).size)

theorem strictly_linear (n : ℕ) (pos : 0 < n) : n < wires n := by
  have h : n ≤ n * (2 * n ^ 3).size :=
    Nat.le_mul_of_pos_right _ (Nat.size_pos.mpr (by positivity))
  unfold wires
  omega

theorem upper (n : ℕ) :
    wires n ≤ n * (Nat.log 2 (2 * n ^ 3) + 1) + (1 + 3 * (Nat.log 2 n + 1)) := by
  have bound (m : ℕ) : m.size ≤ Nat.log 2 m + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
  have last : (n - 1).size ≤ Nat.log 2 n + 1 :=
    (Nat.size_le_size (Nat.sub_le n 1)).trans (bound n)
  exact Nat.add_le_add (Nat.mul_le_mul_left n (bound _))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 last) 1)

theorem iff_superlinear (a : ℝ) :
    (∀ᶠ n : ℕ in atTop, wires n ≤ ⌊(n : ℝ) ^ a⌋₊) ↔ 1 < a := by
  constructor
  · intro fits
    by_contra! le
    obtain ⟨n,one,ok⟩ := ((eventually_ge_atTop 1).and fits).exists
    have small := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr one) le)
    have : wires n ≤ n := by simpa using ok.trans small
    exact (strictly_linear n one).not_ge this
  · intro ha
    have room : ∀ᶠ n : ℕ in atTop,
        ((n * (Nat.log 2 (2 * n ^ 3) + 1) + (1 + 3 * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤
        (n : ℝ) ^ a := by growth
    exact room.mono fun n h => (upper n).trans (Nat.le_floor h)

#print axioms strictly_linear
#print axioms upper
#print axioms iff_superlinear

end ListWireBudget
