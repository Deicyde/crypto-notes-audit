namespace PolyhedronDiameter
open Real

/-- A single facet budget d+k, uniformly in the dimension. -/
theorem fixed_excess (d k : ℕ) : Δ d (d+k) < F k (2*k) := by
  simpa only [Nat.add_sub_cancel_left] using excess_bound d (d+k)

theorem zero_excess (d : ℕ) : Δ d d = 0 := by
  have small : Δ d d < 1 := by
    have h := fixed_excess d 0
    simp only [Nat.add_zero, Nat.mul_zero] at h
    exact h.trans_le (by exact_mod_cast F_zero_le 0)
  simpa using (ENat.lt_add_one_iff (ENat.natCast_ne_top 0)).mp (by simpa using small : Δ d d < (↑(0:ℕ) : ℕ∞) + 1)

theorem uniform_excess (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    Δ d (d+k) ≤ ⌊(2 * ↑(2*k) : ℝ) ^ (2010 * √(logb 2 (2*k)))⌋₊ :=
  (fixed_excess d k).le.trans (Nat.cast_le.mpr (Nat.le_floor (F_le_rpow hk (by omega))))

theorem asymptotic_excess (ε : ℝ) (positive : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ,
      Δ d (d+k) ≤ ⌊(↑(2*k) : ℝ) ^ ((10 * √6 + ε) * √(logb 2 k))⌋₊ := by
  obtain ⟨k₀,h⟩ := asymptotic_length_bound ε positive
  exact ⟨k₀,fun k hk d => (fixed_excess d k).le.trans
    (Nat.cast_le.mpr (Nat.le_floor (h k (2*k) hk (by omega))))⟩

end PolyhedronDiameter
