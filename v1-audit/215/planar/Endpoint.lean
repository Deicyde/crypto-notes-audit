/-- Choose the ratio directly in the induction. No strict bound is needed. -/
theorem direct_flow {F E : Type} [Fintype F] [Fintype E] {D : Multigraph F E} {k : ℕ}
    (pos : 1 ≤ k) (large : D.IsOddEdgeConnected (4*k+3)) : D.HasCircularFlow (2+1/(k:ℝ)) := by
  have hk : (0:ℝ) < k := by exact_mod_cast pos
  have ratio (S : Finset F) : (2*(k:ℝ)+1)*((S.card:ℝ)-1) ≤ ((4*k+3:ℕ):ℝ)*S.card/2 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have h := hasCircularFlow_of_odd_cuts (l := 4*k+3) ⟨2*k+1, by ring⟩
    (by linarith : (1:ℝ) < 2*(k:ℝ)+1) ratio D large
  rwa [show 2*(2*(k:ℝ)+1)/(2*(k:ℝ)+1-1) = 2+1/(k:ℝ) by field_simp <;> ring] at h

theorem planar_homomorphisms : PlanarHomomorphisms := by
  intro V _ G k pos planar girth
  obtain ⟨E, _, H, ⟨loopless, -⟩, rfl, F, _, D, dual⟩ := planar_duality planar
  exact (cycle_iff_flow dual loopless pos).mpr (direct_flow pos (dual.isOddEdgeConnected loopless girth))

end CircularFlows
