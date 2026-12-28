open Finset
namespace EssentialCovers
namespace Bridge

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {C : Finset (Equation K n)}

/-- A proper covering subfamily costs at least one extra row. A maximal
    proper crowded set already has two units of deficit. One more step
    is forced to exhaust the family and gives another two. -/
theorem extra_row
    (h : ∀ y ∈ cube K n, ∀ i, ∃ e ∈ C, e.Holds y ∧ e.coeff i ≠ 0)
    {U : Finset (Equation K n)} (sub : U ⊂ C) (hu : IsCover U) :
    ⌈(n : ℚ) / 2⌉₊ + 2 ≤ #C := by
  classical
  have origin : (0 : Fin n → K) ∈ cube K n := fun _ => .inl rfl
  have all : involved C = univ :=
    eq_univ_of_forall fun i => mem_involved.mpr ((h 0 origin i).imp fun _ he => ⟨he.1, he.2.2⟩)
  obtain ⟨V,vs,vc⟩ := hu.exists_crowded
  obtain ⟨D,hd,maximal⟩ := exists_max_image (C.powerset.filter (fun T => T ⊂ C ∧ Crowded T)) card
    ⟨V,mem_filter.mpr ⟨mem_powerset.mpr (vs.trans sub.1),Finset.ssubset_of_subset_of_ssubset vs sub,vc⟩⟩
  obtain ⟨_,proper,crowded⟩ := mem_filter.mp hd
  unfold Crowded at crowded
  rw [ceil_half]
  by_cases full : involved D = univ
  · rw [full, card_univ, Fintype.card_fin] at crowded
    have := card_lt_card proper
    omega
  obtain ⟨i,missing⟩ := not_forall.mp (mt eq_univ_of_forall full)
  have rest : IsCover (C \ D) := fun y hy => (h y hy i).imp fun e he =>
    ⟨mem_sdiff.mpr ⟨he.1,fun inside => missing (mem_involved.mpr ⟨e,inside,he.2.2⟩)⟩,he.2.1⟩
  obtain ⟨J,hj,bound⟩ := rest.exists_crowded
  have pos := card_pos.mpr bound.nonempty
  unfold Crowded at bound
  obtain ⟨inside,disjoint⟩ := subset_sdiff.mp hj
  have height : #(J ∪ D) = #J + #D := card_union_of_disjoint disjoint
  have width : #(involved (J ∪ D)) ≤ #(involved J) + #(involved D) := by
    rw [involved,union_biUnion]
    exact card_union_le _ _
  have inc := union_subset inside proper.1
  obtain eq|more := inc.eq_or_ssubset
  · rw [eq,all,card_univ,Fintype.card_fin] at width
    rw [eq] at height
    omega
  · have both : Crowded (J ∪ D) := by unfold Crowded; omega
    have := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr inc,more,both⟩)
    omega

/-- Hence at equality every equation must use every coordinate. -/
theorem full_support
    (h : ∀ y ∈ cube K n, ∀ i, ∃ e ∈ C, e.Holds y ∧ e.coeff i ≠ 0)
    (size : #C = ⌈(n : ℚ) / 2⌉₊ + 1) (e) (he : e ∈ C) (i) : e.coeff i ≠ 0 := by
  intro zero
  have rest : IsCover (C.erase e) := fun y hy => (h y hy i).imp fun q hq =>
    ⟨mem_erase.mpr ⟨fun eq => hq.2.2 (eq.symm ▸ zero),hq.1⟩,hq.2.1⟩
  have := extra_row h (erase_ssubset he) rest
  omega

end Bridge
end EssentialCovers
