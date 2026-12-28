namespace Inequalities
variable [Fintype V] [DecidableEq V] (I : Inequalities Q V)

/-- Independent sets can be completed to full bases even on a proper face. -/
theorem extend_at (u : vertices Q) {T : Finset V} (ht : T ∈ I.independentAt u.1) :
    ∃ B, Maximal (· ∈ I.independentAt u.1) B ∧ T ⊆ B ∧ #B = dim Q := by
  obtain ⟨B,h⟩ := exists_maximal (s := (I.independentAt u.1).filter (T ⊆ ·))
    ⟨T,mem_filter.mpr ⟨ht,Subset.rfl⟩⟩
  obtain ⟨hb,inc⟩ := mem_filter.mp h.1
  have max : Maximal (· ∈ I.independentAt u.1) B :=
    ⟨hb,fun _ hu le => h.2 (mem_filter.mpr ⟨hu,inc.trans le⟩) le⟩
  have eq := (mem_filter.mp hb).2
  rw [I.along_eq_bot_of_maximal u.2 max,finrank_bot,zero_add] at eq
  exact ⟨B,max,inc,eq⟩

theorem full_at (u : vertices Q) : ∃ B ∈ I.independentAt u.1, #B = dim Q := by
  obtain ⟨B,hb,_,size⟩ := I.extend_at u (I.isComplex_independentAt _).empty_mem
  exact ⟨B,hb.1,size⟩
end Inequalities

/-- One parameter choice recovers the paper's estimate and a second uses the
    excess of the facet budget over dimension. -/
theorem IsPolyhedron.trim {r s : ℕ} (hQ : IsPolyhedron Q) (few : (facets Q).encard ≤ n)
    (hr : dim Q ≤ r + (2 * dim Q - n)) (hs : n ≤ s + (2 * dim Q - n)) :
    (graph Q).ediam < F r s := by
  classical
  obtain ⟨V, _, I, small⟩ := hQ.exists_inequalities few
  exact I.isLabeling.trim_diameter small I.full_at hr hs

theorem IsPolyhedron.by_links (hQ : IsPolyhedron Q) (few : (facets Q).encard ≤ n) :
    (graph Q).ediam < F (dim Q) n :=
  hQ.trim few (by omega) (by omega)

theorem excess_bound (d n : ℕ) : Δ d n < F (n-d) (2*(n-d)) := by
  refine iSup_lt_F fun _ => iSup_lt_F fun _ => iSup_lt_F fun ⟨hQ, _, eq, few⟩ => ?_
  exact hQ.trim few (by omega) (by omega)

theorem IsPolyhedron.dim_from_basis (hQ : IsPolyhedron Q) (few : (facets Q).encard ≤ n)
    {v : E} (hv : v ∈ vertices Q) : dim Q ≤ n := by
  classical
  obtain ⟨V,_,I,small⟩ := hQ.exists_inequalities few
  obtain ⟨B,_,size⟩ := I.full_at ⟨v,hv⟩
  exact size ▸ ((card_le_univ B).trans small)

theorem diameter_from_links : PolyhedronBound := fun d n =>
  iSup_lt_F fun _ => iSup_lt_F fun _ => iSup_lt_F fun ⟨hQ, _, dimension, few⟩ => dimension ▸ hQ.by_links few
