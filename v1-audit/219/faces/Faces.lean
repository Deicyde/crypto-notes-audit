namespace Inequalities
variable [Fintype V] [DecidableEq V] (I : Inequalities Q V)

/-- The vertices on which all specified rows are tight. No independence
    assumption is made on these rows. -/
def sectionVertices (A : Finset V) : Set (vertices Q) := {u | A ⊆ I.tight u.1}

theorem on_section (A : Finset V) :
    IsLabeling ((graph Q).induce (I.sectionVertices A)) (dim Q)
      (fun w => I.independentAt w.val.val) where
  isComplex w := I.isComplex_independentAt _
  rank w := I.isLabeling.rank w.1
  determines {_ u v} hu hv := Subtype.ext (I.isLabeling.determines (u := u.1) (v := v.1) hu hv)
  connected {T u v} hu hv := by
    obtain ⟨su,size⟩ := (I.mem_independentAt).mp hu
    have sv := ((I.mem_independentAt).mp hv).1
    obtain ⟨p,inside⟩ := I.exists_walk (v := u.1) (u := v.1) (T := A ∪ T)
      (union_subset u.2 su) (union_subset v.2 sv)
    have stay : ∀ w ∈ p.support, w ∈ I.sectionVertices A :=
      fun w hw => subset_union_left.trans (inside w hw)
    refine ⟨p.induce _ stay,fun w hw => I.mem_independentAt.mpr ⟨?_,size⟩⟩
    have visit : w.1 ∈ p.support := by simpa using hw
    exact subset_union_right.trans (inside w.1 visit)

theorem section_diameter (A : Finset V) (few : Fintype.card V ≤ n) :
    ((graph Q).induce (I.sectionVertices A)).ediam < F (n-dim Q) (2*(n-dim Q)) :=
  (I.on_section A).trim_diameter few (fun x => I.full_at x.1) (by omega) (by omega)

end Inequalities
