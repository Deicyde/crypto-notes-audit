import Std

/- Arithmetic for the two endpoints in Note 18, Theorem 29.11(a).
   These are inequalities of natural numbers. No cryptographic results
   or upstream modules are imported. -/
namespace BoundCheck

/-- The stricter condition excludes precisely the last two in-range values. -/
theorem endpoints (m β : Nat) (h : 1 ≤ m) :
    (β ≤ 2 ^ m ∧ ¬ (β + 2 ≤ 2 ^ m)) ↔ β = 2 ^ m - 1 ∨ β = 2 ^ m := by
  have : 2^1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
  omega

private theorem square (t : Nat) : (4+t)*(4+t) ≤ 2^(4+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [← Nat.add_assoc 4 t 1, Nat.pow_succ]
    have h : 4 * t ≤ (4+t) * t := Nat.mul_le_mul_right t (by omega)
    grind

/-- Covers the paper's first parameter choice and the first Lean application.
    The sufficient cutoff here is deliberately simple. -/
theorem linear (q m : Nat) (hm : 4 ≤ m) (hq : q < m) :
    q*m + 2 ≤ 2^m := by
  have h : (q+1)*m ≤ m*m := Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, Nat.one_mul] at h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact Nat.le_trans (by omega) (square t)

/-- A strictly smaller exponent leaves room for both excluded values. -/
theorem power (u m : Nat) (hm : 2 ≤ m) (hu : u < m) :
    2^u + 2 ≤ 2^m := by
  have h1 : 2^u ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^1 ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^m = 2^(m-1) * 2 := by
    rw [← Nat.pow_succ, show (m-1).succ = m by omega]
  omega

/-- The paper's second choice, writing t for the integer binary logarithm. -/
theorem paperPower (r t : Nat) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    2^(4*t) + 2 ≤ 2^(8*r*t) := by
  have : 8*t ≤ 8*r*t := Nat.mul_le_mul_right _ (by omega)
  exact power _ _ (by omega) (by omega)

/-- The separate general-construction result in Lean uses integer division. -/
theorem formalPower (r m : Nat) (hr : 1 < r) (hm : 2 ≤ m) :
    2^(m/r) + 2 ≤ 2^m :=
  power _ _ hm (Nat.div_lt_self (by omega) hr)

#print axioms endpoints
#print axioms linear
#print axioms paperPower
#print axioms formalPower

end BoundCheck
