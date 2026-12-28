namespace GroupDiameter
open Filter Real

theorem reduce {n t : ℕ} (h : PastThreshold n t) : ReducedThreshold n t :=
  ⟨h.two_le, h.le, by linarith [h.log_sq_le, sq_nonneg (log n)]⟩

theorem recover_doubling : DoublingTheorem :=
  fun n t a b h => doubling_theorem n t a b (reduce h)

theorem recover_more : DoublingMixesMore :=
  fun n t a b h => doubling_mixes_more n t a b (reduce h)

theorem recover_third : ThirdOfThePoints :=
  fun n t l h => third_of_the_points n t l (reduce h)

theorem recover_whole : WholeGroup := by
  obtain ⟨C, bound⟩ := whole_group
  exact ⟨C, fun n t l h => bound n t l (reduce h)⟩

theorem recover_mixing : DiameterFromMixing := by
  obtain ⟨C, bound⟩ := diameter_from_mixing
  exact ⟨C, bound.mono fun _ b S μ t m steps h => b S μ t m steps (reduce h)⟩

theorem recover_jordan : JordanBound :=
  jordan_bound.mono fun _ b t G h => b t G (reduce h)

/-- The coefficient before applying the fallback for bounded degrees. -/
theorem eventual_directed :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Equiv.Perm (Fin n)), alternatingGroup (Fin n) ≤ Subgroup.closure S →
      ∀ g ∈ Subgroup.closure S, IsProductOfAtMost (exp (20481 * log n ^ 3 / log (log n))) S g := by
  let t (n : ℕ) := ⌈4096 * (log n ^ 2 / log (log n))⌉₊
  have large : ∀ᶠ n : ℕ in atTop,
      log n ≤ t n ∧ t n + 2 ≤ n ∧ 5 * t n * log n ≤ 20481 * (log n ^ 3 / log (log n)) := by
    simp only [t]; growth
  filter_upwards [large, threshold_order, WholeGroupFrom.words_of_large whole_group] with n hs order words S gen g hg
  have h := (order (t n) (by omega)).2 (Nat.le_ceil _)
  exact (words (t n) h hs.1 hs.2.1 S gen g hg).mono
    (exp_le_exp.mpr (by rw [mul_div_assoc]; exact hs.2.2))

end GroupDiameter
