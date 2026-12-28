/- Keep all distance layers, then link a common label out of each layer. -/
noncomputable section
namespace PolyhedronDiameter
open Finset SimpleGraph
variable {V X : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph X} {d n r s : ℕ}
    {label : X → Family V}

theorem IsLabeling.link_bound (h : IsLabeling G d label) {u v : X} {T : Finset V}
    (hu : T ∈ label u) (hv : T ∈ label v) (hr : d ≤ r + #T) {A : Finset V} (hs : Fintype.card V ≤ s + #A)
    (closed : ∀ x ∈ A, ∀ w, {x} ∪ T ∈ label w → x ∈ T) :
    G.dist u v < F r s := by
  let L := (List.range (G.dist u v + 1)).map (layer G label u)
  let M := L.map (link · T)
  have all (K) (hk : K ∈ L) : T ∈ K := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    obtain ⟨p,inside⟩ := h.connected hu hv
    obtain ⟨w,hw,eq⟩ := exists_mem_support_dist_eq u p (i := i) (by simp)
      (Nat.le_of_lt_succ (List.mem_range.mp hi))
    exact mem_layer.mpr ⟨w,eq,inside w hw⟩
  have minor : IsMinor M L := ⟨L,T,by simp,by simp [L],all,rfl⟩
  have sys := minor.isLayerSystem (h.isLayerSystem u v)
  have belongs (S) (hs : S ∈ unionOf M) : Disjoint S T ∧ #(S ∪ T) ≤ d := by
    obtain ⟨_,term,face⟩ := mem_unionOf.mp hs
    obtain ⟨K,hk,rfl⟩ := List.mem_map.mp term
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨disjoint,full⟩ := mem_link.mp face
    obtain ⟨w,_,hw⟩ := mem_layer.mp full
    exact ⟨disjoint,h.rank w _ hw⟩
  have rank : RankAtMost (unionOf M) r := by
    intro S hS
    obtain ⟨disjoint,small⟩ := belongs S hS
    rw [card_union_of_disjoint disjoint] at small
    omega
  have disj : Disjoint (support (unionOf M)) A := by
    rw [Finset.disjoint_left]
    intro x hx hxa
    obtain ⟨_,term,face⟩ := mem_unionOf.mp (mem_support.mp hx)
    obtain ⟨K,hk,rfl⟩ := List.mem_map.mp term
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨off,full⟩ := mem_link.mp face
    obtain ⟨w,_,hw⟩ := mem_layer.mp full
    exact Finset.disjoint_left.mp off (mem_singleton_self x) (closed x hxa w hw)
  have total := card_le_univ (support (unionOf M) ∪ A)
  rw [card_union_of_disjoint disj] at total
  have bound := sys.length_le (n := s) rank (by omega)
  simp only [M,L,List.length_map,List.length_range] at bound
  exact bound

theorem IsLabeling.common_dist (h : IsLabeling G d label) {u v : X} {T : Finset V}
    (hu : T ∈ label u) (hv : T ∈ label v) (hr : d ≤ r + #T) (hs : Fintype.card V ≤ s + #T) :
    G.dist u v < F r s :=
  h.link_bound hu hv hr (A := T) hs (fun _ hx _ _ => hx)

/-- A full-sized label at each end forces a common independent set. -/
theorem IsLabeling.pair_bound (h : IsLabeling G d label) (few : Fintype.card V ≤ n)
    (full : ∀ x, ∃ B ∈ label x, #B = d)
    (hr : d ≤ r + (2*d-n)) (hs : n ≤ s + (2*d-n)) (u v : X) : G.dist u v < F r s := by
  obtain ⟨A,ha,sa⟩ := full u
  obtain ⟨B,hb,sb⟩ := full v
  have count := card_union_add_card_inter A B
  have total := card_le_univ (A ∪ B)
  exact h.common_dist ((h.isComplex u).subset_mem inter_subset_left ha)
    ((h.isComplex v).subset_mem inter_subset_right hb) (by omega) (by omega)

theorem IsLabeling.trim_diameter (h : IsLabeling G d label) (few : Fintype.card V ≤ n)
    (full : ∀ x, ∃ B ∈ label x, #B = d)
    (hr : d ≤ r + (2*d-n)) (hs : n ≤ s + (2*d-n)) : G.ediam < F r s := by
  refine iSup_lt_F fun u => iSup_lt_F fun v => ?_
  rw [← (h.preconnected u v).coe_dist_eq_edist]
  exact Nat.cast_lt.mpr (h.pair_bound few full hr hs u v)

end PolyhedronDiameter
end
