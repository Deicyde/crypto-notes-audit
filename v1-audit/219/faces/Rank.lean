namespace Inequalities
variable [Fintype V] [DecidableEq V] (I : Inequalities Q V)

/-- Select a basis only among the specified rows. Independence is computed
    on the affine hull, and every discarded row is in its span there. -/
theorem restricted_basis (u : vertices Q) {A : Finset V} (ha : A ⊆ I.tight u.1) :
    ∃ T ⊆ A, T ∈ I.independentAt u.1 ∧ I.along T = I.along A ∧
      ∀ x ∈ A, ∀ w : vertices Q, {x} ∪ T ∈ I.independentAt w.1 → x ∈ T := by
  let L := (I.independentAt u.1).filter (· ⊆ A)
  obtain ⟨T,h⟩ := exists_maximal (s := L)
    ⟨∅,mem_filter.mpr ⟨(I.isComplex_independentAt _).empty_mem,empty_subset _⟩⟩
  obtain ⟨ht,sub⟩ := mem_filter.mp h.1
  have blocks (x) (hx : x ∈ A) (ind : finrank ℝ (I.along (insert x T)) + #(insert x T) ≤ dim Q) :
      x ∈ T := by
    have inc := insert_subset hx sub
    exact h.2 (mem_filter.mpr ⟨I.mem_independentAt.mpr ⟨inc.trans ha,ind⟩,inc⟩)
      (subset_insert x T) (mem_insert_self _ _)
  refine ⟨T,sub,ht,le_antisymm ?_ (I.along_anti sub),?_⟩
  · intro e he
    refine I.mem_along.mpr ⟨(I.mem_along.mp he).1,fun x hx => ?_⟩
    by_contra ne
    have one := card_insert_le x T
    have lt := I.finrank_along_lt he ne
    have small := (I.mem_independentAt.mp ht).2
    exact ne ((I.mem_along.mp he).2 x (blocks x hx (by omega)))
  · intro x hx w hw
    rw [singleton_union] at hw
    exact blocks x hx (I.mem_independentAt.mp hw).2

/-- A bound in the graph of a section, with all prescribed rows removed
    from the alphabet but only their restricted rank removed from dimension. -/
theorem rank_bound (A : Finset V) (few : Fintype.card V ≤ n) :
    ((graph Q).induce (I.sectionVertices A)).ediam < F (finrank ℝ (I.along A)) (n - #A) := by
  refine iSup_lt_F fun u => iSup_lt_F fun v => ?_
  have h := I.on_section A
  rw [← (h.preconnected u v).coe_dist_eq_edist]
  obtain ⟨T,sub,ht,eq,closed⟩ := I.restricted_basis u.1 (A := A) u.2
  have size := I.dim_le T
  rw [eq] at size
  have hv := (I.mem_independentAt (v := v.val.val)).mpr ⟨sub.trans v.2,(I.mem_independentAt.mp ht).2⟩
  exact Nat.cast_lt.mpr (h.link_bound (u := u) (v := v) ht hv size (A := A)
    (by omega) (fun x hx w => closed x hx w.1))

end Inequalities
