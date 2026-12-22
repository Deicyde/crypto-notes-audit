import Std

/-!
Independent arithmetic check of the parameter family for note 172.
The circuit sizes enter as natural-number bounds. This file does not import
the upstream circuit definitions or assert that particular circuits exist.
-/
namespace LiftingAudit

private theorem slack (k : Nat) (hk : 16 ≤ k) :
    336 * (4 * k + 1) ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 16 + j.succ = (16 + j).succ from rfl, Nat.pow_succ]
    omega

theorem sizeBounds (k C u : Nat) (hk : 16 ≤ k) (hC : 1 ≤ C) (hC' : C ≤ 2 ^ k)
    (hu : 1 ≤ u) (hu' : u ≤ 84 * (C * (2 ^ k) ^ 2 + 1) * (4 * k + 1)) :
    let n := 4 * k
    let h := 2 ^ k
    n ≤ h ∧ u ≤ 2 ^ (n - 1) ∧ u < 2 ^ n ∧
    (2 * n + 2) * 2 ^ n ≤ (C * h) ^ 10 * u ∧ (C * h) ^ 10 * u ≤ 2 ^ h := by
  dsimp only
  have gap := slack k hk
  have cube : C * (2 ^ k) ^ 2 ≤ 2 ^ (3 * k) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hC')
    rw [← Nat.pow_mul, ← Nat.pow_add, show k + k * 2 = 3 * k by omega]
    exact Nat.le_refl _
  have cubePos : 1 ≤ 2 ^ (3 * k) := Nat.one_le_two_pow
  have double : 2 * u ≤ 2 ^ (4 * k) := by
    calc
      2 * u ≤ 2 * (84 * (2 * 2 ^ (3 * k)) * (4 * k + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.le_trans hu' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 84 (by omega))))
      _ = 336 * (4 * k + 1) * 2 ^ (3 * k) := by
        rw [show 336 = 2 * (84 * 2) from rfl]
        ac_rfl
      _ ≤ 2 ^ k * 2 ^ (3 * k) := Nat.mul_le_mul_right _ gap
      _ = 2 ^ (4 * k) := by rw [← Nat.pow_add, show k + 3 * k = 4 * k by omega]
  have half : u ≤ 2 ^ (4 * k - 1) := by
    have e : 2 ^ (4 * k) = 2 ^ (4 * k - 1) * 2 := by
      rw [← Nat.pow_succ, show (4 * k - 1).succ = 4 * k by omega]
    omega
  have small : u < 2 ^ (4 * k) := by omega
  refine ⟨by omega, half, small, ?_, ?_⟩
  · calc
      (2 * (4 * k) + 2) * 2 ^ (4 * k) ≤ 2 ^ k * 2 ^ (4 * k) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (k + 4 * k) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ (k * 10) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ k) ^ 10 := Nat.pow_mul ..
      _ ≤ (C * 2 ^ k) ^ 10 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hC) _
      _ ≤ (C * 2 ^ k) ^ 10 * u := Nat.le_mul_of_pos_right _ hu
  · calc
      (C * 2 ^ k) ^ 10 * u ≤ (2 ^ k * 2 ^ k) ^ 10 * 2 ^ (4 * k) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hC') _) (Nat.le_of_lt small)
      _ = 2 ^ ((k + k) * 10 + 4 * k) := by rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) (by omega)

#print axioms sizeBounds
#eval Lean.versionString
end LiftingAudit

namespace LiftingAudit

/-- At h=n, d=1 there is room to add one seed and one binary OR to
    the witness from stack_layers. -/
theorem twoNodes (C h u : Nat) (hc : 1 ≤ C) (hh : 2 ≤ h) (hu : 1 ≤ u) :
    ((C-1)*h)^10 * u + 2 ≤ (C*h)^10 * u := by
  let b := (C-1)*h
  have eq : C*h = b+h := by
    unfold b
    rw [← Nat.succ_mul, show (C-1).succ = C by omega]
  have e1 := Nat.pow_lt_pow_left (Nat.lt_succ_self b) (by decide : 10 ≠ 0)
  have e2 := Nat.pow_lt_pow_left (show b+1 < C*h by omega) (by decide : 10 ≠ 0)
  have e3 := Nat.mul_lt_mul_of_pos_right e1 hu
  have e4 := Nat.mul_lt_mul_of_pos_right e2 hu
  exact Nat.le_trans (Nat.succ_le_succ e3) e4

#print axioms twoNodes
end LiftingAudit
