import Start

/-! At a positive deadline, use the integer characterization of the ceiling.
    The two bounds on L are supplied by the pinned LogStar.lean. -/
namespace Widen.Costs

theorem square (k : Nat) : (k+1)*(k+1) ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases small : k < 2
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl|rfl <;> decide
    have h : 4 ≤ k*k := Nat.mul_le_mul (by omega : 2 ≤ k) (by omega : 2 ≤ k)
    rw [Nat.pow_succ]
    simp only [Nat.succ_mul,Nat.mul_succ] at ih ⊢
    omega

theorem bits_bound {n t : Nat} (hn : 0 < n) (ht : n ≤ t) :
    bits n ≤ bits t ∧ bits t * bits t ≤ 4*t := by
  have pos : t ≠ 0 := by omega
  have lg := Nat.log2_self_le pos
  exact ⟨Nat.succ_le_succ ((Nat.le_log2 pos).mpr
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt hn)) ht)),
    Nat.le_trans (square t.log2) (Nat.mul_le_mul_left 4 lg)⟩

theorem estimates {n t C L m : Nat} (hn : 0 < n) (ht : n ≤ t)
    (constant : 1 ≤ C) (pos : 0 < L) (log : L ≤ bits t)
    (ceil : ∀ b : Nat, m ≤ b ↔ C*t ≤ b*L) : m ≤ C*t ∧ bits n ≤ 4*m := by
  obtain ⟨mono,sq⟩ := bits_bound hn ht
  refine ⟨(ceil _).mpr (Nat.le_mul_of_pos_right _ pos), Nat.le_trans mono ?_⟩
  have lower : t ≤ m*bits t := Nat.le_trans (Nat.le_mul_of_pos_left _ constant)
    (Nat.le_trans ((ceil m).mp (Nat.le_refl _)) (Nat.mul_le_mul_left m log))
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t.log2)
  rw [Nat.mul_assoc]
  exact Nat.le_trans sq (Nat.mul_le_mul_left 4 lower)

#print axioms square
#print axioms bits_bound
#print axioms estimates
end Widen.Costs
