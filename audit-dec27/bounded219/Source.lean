import PolyhedronDiameter.DistanceLayers
import Count
import Route

/- Apply the middle-layer count to the actual convexity condition. For
   the converse, the walk argument certifies the stronger source labeling,
   without choosing a starting vertex. -/
namespace Audit219
open Finset PolyhedronDiameter

variable {X F V H : Type} [Fintype X] [DecidableEq X] [DecidableEq F]
  [DecidableEq H] {p b d : ℕ}

theorem forced [Nonempty X] (rows : X → Finset F) (parity : X → Bool)
    (flip : ∀ x y, x ≠ y → (rows x ∪ rows y).card ≤ p + 1 → parity x ≠ parity y)
    (a b' : X → Fin b → Finset F)
    (acap : ∀ y i, (a y i).card ≤ p + 1) (bcap : ∀ x i, (b' x i).card ≤ p + 1)
    (L : ℕ → Family H) (tag : X → X → Finset H)
    (lo : ∀ x y, tag x y ∈ L 2) (hi : ∀ x y, tag x y ∈ L 4)
    (mid : ∀ x y, tag x y ∈ L 3 → (∃ i, rows x ⊆ a y i) ∨ ∃ i, rows y ⊆ b' x i)
    (ok : PolyhedronDiameter.IsConvex [L 0, L 1, L 2, L 3, L 4]) :
    Fintype.card X ≤ 4 * b := by
  have sub : [L 2, L 3, L 4].Sublist [L 0, L 1, L 2, L 3, L 4] :=
    .cons _ (.cons _ (.refl _))
  exact capacity rows parity flip a b' acap bcap fun x y =>
    mid x y (ok.between _ _ _ sub (mem_inter.mpr ⟨lo x y, hi x y⟩))

def selected (bases : V → Family H) (v : V) : Family H :=
  (bases v).biUnion Finset.powerset

theorem mem_selected {bases : V → Family H} {v : V} {T : Finset H} :
    T ∈ selected bases v ↔ ∃ B ∈ bases v, T ⊆ B := by
  simp [selected]

theorem selected_labeling (G : SimpleGraph V) (bases : V → Family H)
    (existsBasis : ∀ v, (bases v).Nonempty) (size : ∀ v, ∀ B ∈ bases v, B.card = d)
    (owner : ∀ v w B, B ∈ bases v → B ∈ bases w → v = w)
    (connected : ∀ T, Routes G {v | T ∈ selected bases v}) :
    IsLabeling G d (selected bases) := by
  have maximal {T v} (h : Maximal (· ∈ selected bases v) T) : T ∈ bases v := by
    obtain ⟨B,hB,sub⟩ := mem_selected.mp h.1
    have eq := h.eq_of_ge (mem_selected.mpr ⟨B,hB,Subset.rfl⟩) sub
    exact eq.symm ▸ hB
  constructor
  · intro v
    obtain ⟨B,hB⟩ := existsBasis v
    refine ⟨mem_selected.mpr ⟨B,hB,empty_subset _⟩, ?_⟩
    intro S T sub h
    obtain ⟨A,hA,inc⟩ := mem_selected.mp h
    exact mem_selected.mpr ⟨A,hA,Subset.trans sub inc⟩
  · intro v T hT
    obtain ⟨B,hB,sub⟩ := mem_selected.mp hT
    exact (card_le_card sub).trans_eq (size v B hB)
  · intro T u v hu hv
    exact connected T u v hu hv
  · intro T u v hu hv
    exact owner u v T (maximal hu) (maximal hv)

theorem every_root [Fintype H] (G : SimpleGraph V) (bases : V → Family H)
    (existsBasis : ∀ v, (bases v).Nonempty) (size : ∀ v, ∀ B ∈ bases v, B.card = d)
    (owner : ∀ v w B, B ∈ bases v → B ∈ bases w → v = w)
    (connected : ∀ T, Routes G {v | T ∈ selected bases v}) (o v : V) :
    IsLayerSystem ((List.range (G.dist o v + 1)).map (layer G (selected bases) o)) ∧
      G.dist o v < PolyhedronDiameter.F d (Fintype.card H) := by
  have h := selected_labeling G bases existsBasis size owner connected
  exact ⟨h.isLayerSystem o v, h.dist_lt le_rfl o v⟩

#print axioms forced
#print axioms mem_selected
#print axioms selected_labeling
#print axioms every_root
end Audit219
