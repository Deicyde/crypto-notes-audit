import Std

namespace Intervals156

theorem quadratic {j : Nat} (hj : 5 ≤ j) : j * (j+1) ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 5 ≤ j
    · specialize ih h
      rw [Nat.pow_succ]
      have eq : (j+1)*(j+1+1) = j*(j+1) + (j+1) + (j+1) := by
        rw [Nat.mul_succ (j+1), Nat.succ_mul j (j+1)]
      have lower : 2*(j+1) ≤ j*(j+1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have : j = 4 := by omega
      subst j
      decide

theorem digits {s m E : Nat} (hs : s ≤ m^E) :
    s.log2 + 1 ≤ (E+1) * (m.log2+1) := by
  have cap : s ≤ 2^(E*(m.log2+1)) := by
    rw [Nat.mul_comm E, Nat.pow_mul]
    exact Nat.le_trans hs (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) E)
  have low : s.log2 ≤ E*(m.log2+1) := by
    by_cases h : s = 0
    · simp [h, Nat.log2_zero]
    · have strict : s < 2^(E*(m.log2+1)+1) := by
        rw [Nat.pow_succ]
        have := Nat.pow_pos (by decide : 0 < 2) (n := E*(m.log2+1))
        omega
      exact Nat.le_of_lt_succ ((Nat.log2_lt h).2 strict)
  rw [Nat.succ_mul]
  omega

theorem log_cost (E c m : Nat) (large : 2^(5+(c+1)*(E+1)) ≤ m) :
    ∀ s ≤ m^E, (c+1) * (s.log2+1) ≤ m := by
  intro s hs
  have pos : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large)
  have bound := (Nat.le_log2 pos).2 large
  calc
    _ ≤ (c+1)*((E+1)*(m.log2+1)) := Nat.mul_le_mul_left _ (digits hs)
    _ = (c+1)*(E+1)*(m.log2+1) := (Nat.mul_assoc ..).symm
    _ ≤ m.log2*(m.log2+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^m.log2 := quadratic (by omega)
    _ ≤ m := Nat.log2_self_le pos

def coeff (K : Nat) : Nat := 2 + 2*(K*2)^2

theorem dimension {a K m M I : Nat} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (size : M ≤ K*(m^a+1)) (stages : I ≤ M^2) :
    m + M^2 + I + 1 ≤ coeff K * m^(2*a) := by
  have ma : m ≤ m^a := Nat.le_self_pow (by omega) _
  have sq : m ≤ m^(2*a) := Nat.le_self_pow (by omega) _
  have small : M ≤ K*2*m^a := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans size (Nat.mul_le_mul_left _ (by omega))
  have bound : M^2 ≤ (K*2)^2 * m^(2*a) := by
    have hs := Nat.pow_le_pow_left small 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a] at hs
    exact hs
  unfold coeff
  rw [Nat.add_mul, Nat.mul_assoc 2]
  omega

theorem growth {M I : Nat → Nat} {a K : Nat} (c : Nat) (ha : 1 ≤ a)
    (sizes : ∀ m, M m ≤ K*(m^a+1) ∧ I m ≤ (M m)^2) (E : Nat) :
    ∃ N, ∀ m, N ≤ m → 1 ≤ m ∧ c * (m + (M m)^2 + I m + 1) * m^2 ≤ m^(2*a+3) ∧
      ∀ s ≤ m^E, (c+1) * (s.log2+1) ≤ m := by
  refine ⟨1 + c * coeff K + 2^(5+(c+1)*(E+1)), ?_⟩
  intro m large
  have left : 1 + c * coeff K ≤ m := Nat.le_trans (Nat.le_add_right ..) large
  have hm : 1 ≤ m := by omega
  refine ⟨hm, ?_, log_cost E c m (by omega)⟩
  have h := dimension ha hm (sizes m).1 (sizes m).2
  calc
    _ ≤ c * (coeff K * m^(2*a)) * m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c h)
    _ = (c * coeff K) * m^(2*a) * m^2 := by rw [← Nat.mul_assoc c (coeff K)]
    _ ≤ m * m^(2*a) * m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = m^(2*a+3) := by rw [Nat.mul_comm m, ← Nat.pow_succ, ← Nat.pow_add]

#print axioms quadratic
#print axioms digits
#print axioms log_cost
#print axioms dimension
#print axioms growth
end Intervals156
