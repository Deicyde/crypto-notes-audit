/-- Take a counterexample with the smallest analytic rank. Every split costs
at least the target budget. At least one split must cost strictly more. -/
theorem audit_descent (large : 4 ^ (d + 1) ^ 2 ≤ card K) (F : MultilinearMap K V W) :
    (prank F : ℝ) ≤ audit_scale d * arank F := by
  classical
  by_contra! bad
  let C := audit_scale d
  have hC : 0 ≤ C := zero_le_one.trans audit_scale_one
  have : Finite (MultilinearMap K V W) := Module.finite_of_finite K
  let Bad := {H : MultilinearMap K V W // C * arank H < prank H}
  have : Nonempty Bad := ⟨⟨F, bad⟩⟩
  obtain ⟨G, least⟩ := Finite.exists_min fun H : Bad => arank H.val
  have violation : C * arank G.val < prank G.val := G.property
  have pos : 0 < arank G.val := by
    apply arank_pos
    intro eq
    rw [eq, prank_zero, Nat.cast_zero] at violation
    exact (not_lt_of_ge (mul_nonneg hC (arank_nonneg _))) violation
  have strict (D : Splitting G.val) (less : arank D.rem < arank G.val) :
      C * arank G.val < prank D.main + C * arank D.rem := by
    have ok : (prank D.rem : ℝ) ≤ C * arank D.rem :=
      le_of_not_gt fun bad' => (not_le.mpr less) (least ⟨D.rem, bad'⟩)
    have sub := prank_add_le D.main D.rem
    rw [← D.eq_add, ← Nat.cast_le (α := ℝ), Nat.cast_add] at sub
    linarith
  obtain ⟨μ, budget, decay⟩ := audit_peel large G.val
  have lower (D : Splitting G.val) (_ : D ∈ μ.support) :
      C * arank G.val ≤ prank D.main + C * arank D.rem := by
    rcases lt_or_ge (arank D.rem) (arank G.val) with h|h
    · exact (strict D h).le
    · exact (mul_le_mul_of_nonneg_left h hC).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  obtain ⟨D, mem, small⟩ := μ.exists_mem_le_ex fun E => arank E.rem
  have impossible := μ.ex_lt_ex lower ⟨D, mem, strict D (by linarith)⟩
  rw [Law.ex_const] at impossible
  exact (not_lt.mpr budget) impossible

theorem prank_le_of_large (large : 4 ^ (d + 1) ^ 2 ≤ card K) (F : MultilinearMap K V W) :
    (prank F : ℝ) ≤ d * 2 ^ (d + 2) * arank F := by
  refine (audit_descent large F).trans (mul_le_mul_of_nonneg_right ?_ (arank_nonneg _))
  unfold audit_scale
  rw [pow_add]
  linarith [show (0 : ℝ) ≤ (d : ℝ) * 2 ^ d by positivity, Nat.cast_nonneg (α := ℝ) d]
