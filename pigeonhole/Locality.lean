import FregeModP.LowerBounds.Locality

/-! A local view containing an unmatched vertex is already a test at its own degree.
    This removes the second copy of W in the upstream proof. -/
noncomputable section
namespace FregeModP
open ProofSystems Finset Submodule

variable {p m n r : ℕ} {V : Type} {W : Finset (Vertex m n)}
  {f : Matching m n → ZMod p} {x : Matching m n → V → Bool} {Φ : CNF V}

/-- The indicator of a single deficient view belongs to I at the degree of the view. -/
theorem deficient_view {μ : Matching m n} {v : Vertex m n} (hv : v ∈ W) (free : ¬ Covers μ v) :
    indicator p (fun ν : Matching m n => ∀ u ∈ W, ∀ e ∈ cellsAt u, e ∈ μ.1 ↔ e ∈ ν.1) ∈
      (board p m n).I #W := by
  let P (u : Vertex m n) (ν : Matching m n) := ∀ e ∈ cellsAt u, e ∈ μ.1 ↔ e ∈ ν.1
  have empty : indicator p (P v) = unmatched p v := by
    funext ν
    rw [indicator_apply, unmatched_apply]
    exact if_congr (by unfold P; unfold Covers at free; grind) rfl rfl
  change indicator p (fun ν => ∀ u ∈ W, P u ν) ∈ _
  rw [← prod_indicator, ← prod_erase_mul _ _ hv, empty]
  have hp := (board p m n).prod_mem (s := W.erase v) fun u _ => same_partner_mem (p := p) μ u
  have pos := card_pos.mpr ⟨v, hv⟩
  exact (board p m n).mul_test hp (unmatched_mem v) (by rw [card_erase_of_mem hv, mul_one]; omega)

/-- A local function vanishing on all covered views is a sum of deficient views. -/
theorem Determines.exactTest (h : Determines W f)
    (vanishes : ∀ μ, (∀ v ∈ W, Covers μ v) → f μ = 0) :
    f ∈ (board p m n).I #W := by
  let view (μ : Matching m n) := {e ∈ μ.1 | ∃ v ∈ W, e ∈ cellsAt v}
  have same_view (μ ν) : view μ = view ν ↔ ∀ v ∈ W, ∀ e ∈ cellsAt v, e ∈ μ.1 ↔ e ∈ ν.1 := by
    simp only [view, Finset.ext_iff, mem_filter]
    grind
  have split : f = ∑ σ ∈ univ.image view, f * indicator p (σ = view ·) := funext fun ν => by
    rw [Finset.sum_apply, sum_eq_single_of_mem _ (mem_image_of_mem view (mem_univ ν)) fun σ _ ne => by simp [ne]]
    simp
  rw [split]
  refine sum_mem (forall_mem_image.2 fun μ _ => ?_)
  have constant : f * indicator p (view μ = view ·) = (f μ) • indicator p (view μ = view ·) := by
    funext ν
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases same : view μ = view ν
    · rw [h μ ν ((same_view μ ν).1 same)]
    · simp [same]
  rw [constant]
  by_cases full : ∀ v ∈ W, Covers μ v
  · rw [vanishes μ full, zero_smul]
    exact zero_mem _
  · push Not at full
    obtain ⟨v, hv, free⟩ := full
    exact smul_mem _ _ (mem_of_eq (deficient_view hv free) (indicator_congr (same_view μ)))

/-- The very same interface as LocallyTrue.interprets, at r instead of 2r. -/
theorem LocallyTrue.exactInterprets (h : LocallyTrue r x Φ) : (board p m n).Interprets r Φ := by
  classical
  let Occurs (v : V) := ∃ C ∈ Φ, ∃ l ∈ C, l.1 = v
  refine ⟨fun v μ => if Occurs v then x μ v else false, fun v => ?_, fun C hC => ?_⟩
  · by_cases occurs : Occurs v
    · simp only [ite_eq_left occurs]
      obtain ⟨C, hC, l, hl, rfl⟩ := occurs
      obtain ⟨W, few, determined, -⟩ := h C hC
      refine Equations.mono_B _ (Determines.degree (W := W) fun μ ν same => ?_) few
      simp [determined l hl μ ν same]
    · exact mem_of_eq (zero_mem _) (indicator_eq_zero (by simp [occurs]))
  · obtain ⟨W, few, determined, holds⟩ := h C hC
    refine (Determines.clause_identity (p := p) determined fun h hh l hl => ?_).elim fun falsity identity =>
      mem_of_eq (add_mem_sup (Equations.mono_I _ (falsity.exactTest fun μ all => by simp [holds μ all]) few) identity)
        (by ring)
    have occurs : Occurs l.1 := ⟨C, hC, l, hl, rfl⟩
    exact Submodule.mul_mem_mul (Equations.mono_B _ hh.degree few)
      (subset_span ⟨l, hl, by simp only [ite_eq_left occurs]⟩)

#print axioms Determines.exactTest
#print axioms LocallyTrue.exactInterprets

end FregeModP
