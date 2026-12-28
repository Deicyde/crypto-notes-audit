/-- The deficit of each new point against the dimension of its allowed kernel.
The conditioning here reveals only the old point and later *values*. -/
def Tensor.audit_gap (F : Tensor K d σ) (μ : Law (Sample K d σ)) (i : Fin d) : ℝ :=
  card σ - F.stepRank μ i - condEntropy K μ (·.p i) (fun ω => (ω.u, tailFrom (i + 1) ω.p))

theorem IsFamily.audit_gap_nonneg (h : IsFamily F η μ) (i : Fin d) : 0 ≤ F.audit_gap μ i := by
  apply sub_nonneg.mpr
  refine condEntropy_le_of_mulVec_eq_zero K μ _ _ _ (fun _ _ e => ?_)
    fun ω hω => (F.system_mulVec_new ..).trans (h.stages_point hω i.2.le)
  rw [Prod.mk.injEq, tailFrom_eq_iff] at e
  exact F.system_congr (fun j _ => congrFun e.1 j) e.2

/-- Additive change of shortfall. No lower bound for point entropy is assumed. -/
theorem IsFamily.audit_step (h : IsFamily F η μ) (i : Fin d) :
    F.stepRank μ i ≤ shortfall μ (i + 1) ∧
      shortfall μ i - shortfall μ (i + 1) ≤ F.audit_gap μ i := by
