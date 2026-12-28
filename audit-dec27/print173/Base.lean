import Helpers

/-! Distinct identifiers in the ordering-principle program and in the
renumbering of arbitrary listings. Distinct clause labels are compatible
with equality of the clauses themselves. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing List

def Unique {α : Type} (L : Listing α) : Prop :=
  L.1.Nodup ∧ (L.2.map Prod.fst).Nodup

theorem pair_indices (t m n : ℕ) :
    ((range m).flatMap fun i => (range n).map fun j => [t,i,j]).Nodup := by
  refine unique_flat nodup_range (fun _ => nodup_range.map ?_) ?_
  · intro x y
    simp
  · intro x y z hx hy
    obtain ⟨_,_,rfl⟩ := mem_map.mp hx
    obtain ⟨_,_,eq⟩ := mem_map.mp hy
    exact (List.cons.inj (List.cons.inj eq).2).1.symm

theorem triple_indices (t m : ℕ) :
    ((range m).flatMap fun i => (range m).flatMap fun j =>
      (range m).map fun k => [t,i,j,k]).Nodup := by
  refine unique_flat nodup_range (fun i => ?_) ?_
  · refine unique_flat nodup_range (fun _ => nodup_range.map ?_) ?_
    · intro x y
      simp
    · intro x y z hx hy
      obtain ⟨_,_,rfl⟩ := mem_map.mp hx
      obtain ⟨_,_,eq⟩ := mem_map.mp hy
      exact (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1.symm
  · intro x y z hx hy
    obtain ⟨_,_,h⟩ := mem_flatMap.mp hx
    obtain ⟨_,_,rfl⟩ := mem_map.mp h
    obtain ⟨_,_,h'⟩ := mem_flatMap.mp hy
    obtain ⟨_,_,eq⟩ := mem_map.mp h'
    exact (List.cons.inj (List.cons.inj eq).2).1.symm

theorem unique_ordering (m : ℕ) : Unique (ordering m) := by
  simp only [Unique, ordering, pieces, map_append, map_flatMap, map_map, Function.comp_def]
  constructor
  · refine unique_cat (pair_indices _ _ _) (pair_indices _ _ _) ?_
    intro z hz hz'
    obtain ⟨_,_,h⟩ := mem_flatMap.mp hz
    obtain ⟨_,_,rfl⟩ := mem_map.mp h
    obtain ⟨_,_,h'⟩ := mem_flatMap.mp hz'
    obtain ⟨_,_,eq⟩ := mem_map.mp h'
    simp at eq
  · refine unique_cat (unique_cat (nodup_range.map (by intro x y; simp))
      (triple_indices _ _) ?_) (pair_indices _ _ _) ?_
    · intro z hz hz'
      obtain ⟨_,_,rfl⟩ := mem_map.mp hz
      obtain ⟨_,_,h⟩ := mem_flatMap.mp hz'
      obtain ⟨_,_,h'⟩ := mem_flatMap.mp h
      obtain ⟨_,_,eq⟩ := mem_map.mp h'
      simp at eq
    · intro z hz hz'
      obtain ⟨_,_,h⟩ := mem_flatMap.mp hz'
      obtain ⟨_,_,rfl⟩ := mem_map.mp h
      simp at hz

theorem unique_positions {xs : List Word} (h : xs.Nodup) :
    (xs.map (fun x => xs.idxOf x)).Nodup :=
  h.map_on fun _ hx _ _ eq => (idxOf_inj hx).mp eq

theorem Unique.renumber {L : Listing Word} (h : Unique L) : Unique L.renumber := by
  refine ⟨unique_positions h.1,?_⟩
  simpa only [DepthHierarchy.Listing.renumber, List.map_map, Function.comp_def] using
    unique_positions h.2

#print axioms pair_indices
#print axioms triple_indices
#print axioms unique_ordering
#print axioms unique_positions
#print axioms Unique.renumber
end Print173
