  have compare : condEntropy K μ (·.p i) (fun ω => (ω.u, tailFrom (i + 1) ω.p)) ≤
      condEntropy K μ (·.p i) others := by
    apply condEntropy_le_of_determines
    intro ω ω' e
    rw [Prod.mk.injEq, tailFrom_eq_iff] at e
    exact (others_eq _ _).2 ⟨fun j _ => congrFun e.1 j, e.2⟩
  rw [shortfall, shortfall, before, after, Tensor.audit_gap]
  constructor <;> linarith

/-- At every stage we can spend at most the sum of all deficits. -/
theorem IsFamily.audit_charge (h : IsFamily F η μ) (i : Fin d) :
    F.stepRank μ i ≤ Map.arank F + ∑ j, F.audit_gap μ j := by
  have last : shortfall μ d = Map.arank F := by
    have (ω : Sample K d σ) : splice d ω.u ω.p = ω.u := funext fun j => ite_eq_left j.2
    simp [shortfall, this, h.start]
  let v (j : ℕ) := shortfall μ (max (i.val + 1) j)
  have piece (j : Fin d) : v j - v (j.val + 1) ≤ F.audit_gap μ j := by
    by_cases hj : j.val ≤ i.val
    · simpa [v, max_eq_left (show j.val ≤ i.val + 1 by omega),
        max_eq_left (show j.val + 1 ≤ i.val + 1 by omega)] using h.audit_gap_nonneg j
    · simpa [v, max_eq_right (show i.val + 1 ≤ j.val by omega),
        max_eq_right (show i.val + 1 ≤ j.val + 1 by omega)] using (h.audit_step j).2
  have total := Finset.sum_le_sum (s := .univ) fun j _ => piece j
  rw [Fin.sum_univ_eq_sum_range (fun j => v j - v (j + 1)), Finset.sum_range_sub'] at total
  have first : v 0 = shortfall μ (i + 1) := by simp [v]
  have final : v d = Map.arank F := by simpa [v, max_eq_right (show i.val + 1 ≤ d by omega)] using last
  rw [first, final] at total
  linarith [(h.audit_step i).1]

/-- Keep the total deficit when comparing joint entropies. -/
theorem Tensor.audit_sum (F : Tensor K d σ) (μ : Law (Sample K d σ)) :
    (∑ j, F.audit_gap μ j) = entropy K μ (·.u) + (d * card σ - ∑ j, F.stepRank μ j) -
      entropy K μ (fun ω => (ω.u, ω.p)) := by
  rw [entropy_chain_tuple]
  simp only [Tensor.audit_gap, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_fin, nsmul_eq_mul]
  ring
