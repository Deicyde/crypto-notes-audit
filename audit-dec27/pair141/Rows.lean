import TractableCSP.LichterPago.LocalDistributions

/-! A row on a set of pairs reads the two entries from the same old row.
Every compatible paired assignment has exactly the multiplicity of its
underlying assignment on the footprint, even if pairs overlap or repeat an endpoint. -/

noncomputable section
namespace TractableCSP.Pair141
open LichterPago Finset Classical

variable {V D : Type} [DecidableEq V] {k : ℕ}

def footprint (U : Finset (V × V)) : Finset V := U.image Prod.fst ∪ U.image Prod.snd

theorem cover (U : Finset (V × V)) : ∀ v ∈ U, v.1 ∈ footprint U ∧ v.2 ∈ footprint U :=
  fun _ hv => ⟨mem_union_left _ (mem_image_of_mem _ hv),mem_union_right _ (mem_image_of_mem _ hv)⟩

theorem size (U : Finset (V × V)) : (footprint U).card ≤ 2 * U.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem footprint_mono {W U : Finset (V × V)} (sub : W ⊆ U) : footprint W ⊆ footprint U :=
  union_subset_union (image_subset_image sub) (image_subset_image sub)

def lift (L : LocalDistributions (2*k) V D) : LocalDistributions k (V × V) (D × D) where
  Row := L.Row
  row U i v := (L.row (footprint U) i v.1,L.row (footprint U) i v.2)
  fit {W U} sub small := by
    obtain ⟨σ,eq⟩ := L.fit (footprint_mono sub) ((size U).trans (Nat.mul_le_mul_left 2 small))
    exact ⟨σ,fun i v hv => Prod.ext (eq i v.1 (cover W v hv).1) (eq i v.2 (cover W v hv).2)⟩

variable [Fintype V]

theorem count_lift (L : LocalDistributions (2*k) V D) (z : Partial (V × V) (D × D))
    (hz : z ∈ (lift L).support) : ∃ y ∈ L.support, (lift L).count z = L.count y := by
  obtain ⟨small,i,hi⟩ := hz
  let U := footprint (vars z)
  let y := tupleOn U (L.row U i)
  have dom : vars y = U := vars_tupleOn
  have rows (j : L.Row) : Contains ((lift L).row (vars z) j) z ↔ Contains (L.row (vars y) j) y := by
    rw [dom,show y = tupleOn U (L.row U i) from rfl,contains_tupleOn]
    constructor
    · intro hj v hv
      have eq (w : V × V) (hw : w ∈ vars z) :
          (lift L).row (vars z) j w = (lift L).row (vars z) i w :=
        Option.some.inj ((hj w hw).symm.trans (hi w hw))
      rcases mem_union.mp hv with first|second
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp first
        exact congrArg Prod.fst (eq w hw)
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp second
        exact congrArg Prod.snd (eq w hw)
    · intro agree w hw
      obtain ⟨hf,hs⟩ := cover (vars z) w hw
      exact (hi w hw).trans (congrArg some (Prod.ext (agree _ hf).symm (agree _ hs).symm))
  have bound : #(vars y) ≤ 2*k := by
    rw [dom]
    exact (size _).trans (Nat.mul_le_mul_left 2 small)
  refine ⟨y,⟨bound,i,(rows i).mp hi⟩,?_⟩
  unfold LocalDistributions.count
  exact sum_congr rfl fun j _ => if_congr (rows j) rfl rfl

#print axioms cover
#print axioms size
#print axioms footprint_mono
#print axioms lift
#print axioms count_lift

end TractableCSP.Pair141
end
