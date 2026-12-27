import Std

/-! Extraction of row exponents for the two terms of
(A^(s q) - A^s) U^H in note 195. The matrix expansion is separate. -/

namespace Sharp
variable {h q : Nat}

theorem cutoff (big : 4 ≤ h) (size : q = h*h) :
    h * (3*q-1) < q*q := by
  have qpos : 1 ≤ q := size ▸ Nat.mul_pos (by omega) (by omega)
  have := Nat.mul_le_mul_right q big
  have small : 3*q-1 < h*q := by omega
  have bound := Nat.mul_lt_mul_of_pos_left small (show 0<h by omega)
  rwa [← Nat.mul_assoc h h q, ← size] at bound

theorem remove_factor (large : 1 ≤ q) (size : q = h*h) (j : Nat)
    (div : h*q ∣ j*(q-1)) : h*q ∣ j := by
  have high : h*q ∣ j*(q*q) := by
    apply Nat.dvd_trans _ (Nat.dvd_mul_left (q*q) j)
    apply Nat.mul_dvd_mul_right
    rw [size]
    exact Nat.dvd_mul_right h h
  have low := Nat.dvd_mul_right_of_dvd div (q+1)
  have prod : (q-1)*(q+1) = q*q-1 := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [Nat.mul_assoc, prod, Nat.mul_sub, Nat.mul_one] at low
  have atLeast : j ≤ j*(q*q) := Nat.le_mul_of_pos_right j (Nat.mul_pos large large)
  have eq : j*(q*q) - (j*(q*q)-j) = j := by omega
  exact eq ▸ Nat.dvd_sub high low

theorem sole_top (big : 4 ≤ h) (size : q = h*h)
    (j n t : Nat) (small : j ≤ q+1)
    (degree : n + h*(j*(q-1)) = t*(q*q)) :
    q*q ∣ n ↔ j = 0 := by
  have qpos : 1 ≤ q := size ▸ Nat.mul_pos (by omega) (by omega)
  constructor
  · intro keeps
    have total : q*q ∣ n + h*(j*(q-1)) := degree.symm ▸ Nat.dvd_mul_left (q*q) t
    have part := (Nat.dvd_add_iff_right keeps).mpr total
    rw [show q*q = h*(h*q) by rw [← Nat.mul_assoc h h q, ← size]] at part
    have bound := remove_factor qpos size j (Nat.dvd_of_mul_dvd_mul_left (by omega) part)
    apply Classical.byContradiction
    intro ne
    have bound2 := Nat.le_of_dvd (by omega) bound
    have := Nat.mul_le_mul_right q big
    omega
  · rintro rfl
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at degree
    rw [degree]
    exact Nat.dvd_mul_left _ _

theorem parameters (big : 4 ≤ h) (size : q = h*h) (t : Nat) (lo : 1 ≤ t) (hi : t ≤ 2*h) :
    ∃ H s : Nat, H < q ∧ 1 ≤ s ∧ s ≤ 2 ∧ 2*H+s = t*h ∧ h*(s*q+H)<q*q := by
  have up := Nat.mul_le_mul_right h hi
  rw [Nat.mul_assoc, ← size] at up
  have down := Nat.mul_le_mul_right h lo
  let H := (t*h-1)/2
  let s := t*h - 2*H
  have spec : H < q ∧ 1 ≤ s ∧ s ≤ 2 ∧ 2*H+s = t*h := by unfold s H; omega
  refine ⟨H,s,spec.1,spec.2.1,spec.2.2.1,spec.2.2.2,?_⟩
  have := Nat.mul_le_mul_right q spec.2.2.1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left h (by omega)) (cutoff big size)

#print axioms parameters
#print axioms cutoff
#print axioms remove_factor
#print axioms sole_top
end Sharp
