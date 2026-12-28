import Core

/- Non-repetition for the actual name and label loops. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing

variable {α β γ : Type}

theorem unique_cat {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (apart : ∀ z, z ∈ xs → z ∈ ys → False) : (xs ++ ys).Nodup :=
  hx.append hy (fun {z} => apart z)

theorem unique_loop {xs : List α} {key : α → β} {f : α → List γ}
    (hx : (xs.map key).Nodup) (inner : ∀ x, (f x).Nodup)
    (sep : ∀ x y z, z ∈ f x → z ∈ f y → key x = key y) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hx
    rw [List.flatMap_cons]
    refine unique_cat (inner x) (ih hx.2) ?_
    intro z hz hz'
    obtain ⟨y,hy,hzy⟩ := List.mem_flatMap.mp hz'
    exact hx.1 (List.mem_map.mpr ⟨y,hy,(sep x y z hz hzy).symm⟩)

theorem unique_flat {xs : List α} {f : α → List γ} (hx : xs.Nodup) (inner : ∀ x, (f x).Nodup)
    (sep : ∀ x y z, z ∈ f x → z ∈ f y → x = y) : (xs.flatMap f).Nodup :=
  unique_loop (key := id) (by simpa using hx) inner sep

theorem unique_chains {L : Listing ℕ} (hv : L.1.Nodup) (hc : (L.2.map Prod.fst).Nodup) :
    ((chains L).map Prod.fst).Nodup := by
  simp only [chains, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
  refine unique_cat (hv.map (by intro x y; simp)) (unique_loop hc ?_ ?_) ?_
  · exact fun _ => List.nodup_range.map (by intro x y; simp)
  · intro x y z hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hy
    exact (List.cons.inj eq).1.symm
  · intro z hz hz'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hz'
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    simp at eq

#print axioms unique_cat
#print axioms unique_loop
#print axioms unique_flat
#print axioms unique_chains
end Print173
