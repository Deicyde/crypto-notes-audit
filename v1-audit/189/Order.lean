import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Group.Conj

namespace LoopOrder

variable {G : Type} [Group G] {a t : G} {n : ℕ}

/-- Consecutive equal-order powers force the conjugate to commute with t
when t has finite order. The ambient group need not be finite. -/
theorem finite_commute (same : orderOf a = orderOf t) (eq : a ^ n = t ^ (n + 1))
    (fin : IsOfFinOrder t) : Commute t a := by
  have equal : orderOf (t ^ n) = orderOf (t ^ (n+1)) := by
    rw [← eq]
    exact orderOf_eq_orderOf_iff.mpr fun j => by
      rw [← pow_mul, ← pow_mul]
      exact orderOf_eq_orderOf_iff.mp same.symm _
  have full : orderOf (t ^ n) = orderOf t := by
    apply Nat.dvd_antisymm (orderOf_pow_dvd _)
    apply orderOf_dvd_of_pow_eq_one
    have one : (t ^ (n+1)) ^ orderOf (t ^ n) = 1 := by
      rw [equal, pow_orderOf_eq_one]
    rw [pow_right_comm, pow_succ, ← pow_right_comm, pow_orderOf_eq_one, one_mul] at one
    exact one
  have cop : (orderOf t).Coprime n := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_of_mul_eq_mul_left fin.orderOf_pos
    have aux := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf t) n)
    rw [← fin.orderOf_pow t n, full] at aux
    simpa using aux
  obtain ⟨i, j, combo⟩ := cop.isCoprime
  have c₁ : Commute t (a ^ orderOf t) := by rw [← same, pow_orderOf_eq_one]; exact .one_right _
  have c₂ : Commute t (a ^ n) := by rw [eq]; exact .self_pow _ _
  have h := (c₁.zpow_right i).mul_right (c₂.zpow_right j)
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul', ← zpow_mul', ← zpow_add, combo, zpow_one] at h
  exact h

/-- W is required to vanish whenever the two encoded letters commute.
The condition is used only at the given pair. -/
theorem finite_vanish {p W : G} (n : ℕ)
    (first : (p^2)⁻¹ * (t^n) * p^2 = t^(n+1))
    (second : (p*W)^3 = p^2)
    (layers : Commute t ((p^2)⁻¹ * t * p^2) → W = 1)
    (fin : IsOfFinOrder t) : p = 1 ∧ t = 1 := by
  let φ := MulAut.conj ((p^2)⁻¹)
  have value (x : G) : φ x = (p^2)⁻¹ * x * p^2 := by simp only [φ, MulAut.conj_apply, inv_inv]
  have eq : (φ t)^n = t^(n+1) := by rw [← map_pow, value, first]
  have comm := finite_commute (φ.orderOf_eq t) eq fin
  rw [value] at comm
  rw [layers comm, mul_one, pow_succ] at second
  have hp : p = 1 := by simpa using second
  refine ⟨hp, ?_⟩
  rw [hp, one_pow, inv_one, one_mul, mul_one, pow_succ] at first
  exact (mul_left_cancel (show t^n * t = t^n * 1 by rw [mul_one]; exact first.symm))

/-- Any natural power already has a single commutator expression using
the fixed first relation alone. -/
theorem power_commutator {p : G} (n r : ℕ)
    (first : (p^2)⁻¹ * (t^n) * p^2 = t^(n+1)) :
    (p^2)⁻¹ * t^(n*r) * p^2 * (t^(n*r))⁻¹ = t^r := by
  let φ := MulAut.conj ((p^2)⁻¹)
  have value (x : G) : φ x = (p^2)⁻¹ * x * p^2 := by simp only [φ, MulAut.conj_apply, inv_inv]
  rw [← value, pow_mul, map_pow, value, first, ← pow_mul, Nat.add_mul, one_mul,
    Nat.add_comm, pow_add, pow_mul t n, mul_inv_cancel_right]

#print axioms power_commutator
#print axioms finite_commute
#print axioms finite_vanish
end LoopOrder
