import Std

namespace Scale167

/-- Choose the last side whose cubic upper bound still fits. -/
theorem bracket (C N : Nat) (start : C ≤ N) (positive : 0 < C) :
    ∃ m : Nat, 1 ≤ m ∧ C*m^3 ≤ N ∧ N < C*(m+1)^3 := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases first : C ≤ N
    · obtain ⟨m, hm, ok, last⟩ := ih first
      by_cases stop : N+1 < C*(m+1)^3
      · exact ⟨m, hm, by omega, stop⟩
      · have more : C*(m+1)^3 < C*(m+1+1)^3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) positive
        exact ⟨m+1, by omega, by omega, by omega⟩
    · refine ⟨1, by decide, ?_, ?_⟩
      · simpa using start
      · simp
        omega

/-- The SAME index witnesses the pair, before choosing which answer is wanted.
The side is within a fixed factor of the real cube-root scale. -/
theorem pair {C N : Nat} (ok : C ≤ N) (pos : 0 < C)
    (size : Nat → Bool → Nat) (hard : Nat → Bool → Prop)
    (bounds : ∀ m, 1 ≤ m → ∀ b, m^3 ≤ size m b ∧ size m b ≤ C*m^3)
    (both : ∀ m, 1 ≤ m → ∀ b, hard m b) :
    ∃ m : Nat, 1 ≤ m ∧ N < (8*C)*m^3 ∧
      ∀ b, size m b ≤ N ∧ N < (8*C)*size m b ∧ hard m b := by
  obtain ⟨m, hm, fits, next⟩ := bracket C N ok pos
  have scale : N < (8*C)*m^3 := by
    have step := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) 3)
    rw [Nat.mul_pow] at step
    have eq : C*(2^3*m^3) = (8*C)*m^3 := by
      rw [← Nat.mul_assoc, Nat.mul_comm C]
    rw [eq] at step
    exact Nat.lt_of_lt_of_le next step
  exact ⟨m, hm, scale, fun b => ⟨Nat.le_trans (bounds m hm b).2 fits,
    Nat.lt_of_lt_of_le scale (Nat.mul_le_mul_left _ (bounds m hm b).1), both m hm b⟩⟩

#print axioms bracket
#print axioms pair
end Scale167
