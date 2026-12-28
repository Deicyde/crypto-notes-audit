import PolyhedronDiameter.Main
import Source
import Triple
import Cycle

/- The same layer bound applies whether the retained bases depend on the
   root or certify all distances simultaneously. Quantify over graphs
   after fixing the growth constant and after fixing the asymptotic cutoff. -/
namespace Audit219
open PolyhedronDiameter Real Finset

variable {V H : Type} [Fintype H] [DecidableEq H]

/- Apply the actual interval condition to the 4k-gon incidence sets.
    Only the three indicated levels and the collapsed-row counts enter. -/
omit [Fintype H] in
theorem cycle_forced {k b : ℕ} [NeZero k]
    (a b' : Pattern k → Fin b → Finset ℕ)
    (acap : ∀ y i, (a y i).card ≤ 3) (bcap : ∀ x i, (b' x i).card ≤ 3)
    (L : ℕ → Family H) (tag : Pattern k → Pattern k → Finset H)
    (lo : ∀ x y, tag x y ∈ L 2) (hi : ∀ x y, tag x y ∈ L 4)
    (mid : ∀ x y, tag x y ∈ L 3 →
      (∃ i, cycleRows x ⊆ a y i) ∨ ∃ i, cycleRows y ⊆ b' x i)
    (ok : IsLayerSystem [L 0, L 1, L 2, L 3, L 4]) : k ≤ b := by
  have h := forced (p := 2) cycleRows cycleParity cycle_flip a b' acap bcap L tag lo hi mid ok.convex
  rw [patterns] at h
  omega

/- A root on the first level of the stacked example can be a diameter
    endpoint. After relabeling both cycles, omit its own index and both
    neighbours. The tags on the remaining square occur at distances 3
    and 5. Losing three indices does not lower the integral bound. -/
omit [Fintype H] in
theorem endpoint_forced {k b : ℕ} {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (e : X ↪ Pattern k) (many : 4 * k ≤ Fintype.card X + 3)
    (a b' : X → Fin b → Finset ℕ)
    (acap : ∀ y i, (a y i).card ≤ 3) (bcap : ∀ x i, (b' x i).card ≤ 3)
    (L : ℕ → Family H) (tag : X → X → Finset H)
    (lo : ∀ x y, tag x y ∈ L 3) (hi : ∀ x y, tag x y ∈ L 5)
    (mid : ∀ x y, tag x y ∈ L 4 →
      (∃ i, cycleRows (e x) ⊆ a y i) ∨ ∃ i, cycleRows (e y) ⊆ b' x i)
    (ok : IsLayerSystem [L 0, L 1, L 2, L 3, L 4, L 5]) : k ≤ b := by
  have sub : [L 3, L 4, L 5].Sublist [L 0, L 1, L 2, L 3, L 4, L 5] :=
    .cons _ (.cons _ (.cons _ (.refl _)))
  have h := capacity (p := 2) (fun x => cycleRows (e x)) (fun x => cycleParity (e x))
    (fun x y ne => cycle_flip _ _ (e.injective.ne ne)) a b' acap bcap fun x y =>
      mid x y (ok.convex.between _ _ _ sub (mem_inter.mpr ⟨lo x y, hi x y⟩))
  omega

theorem layer_cost (G : SimpleGraph V) (L : V → Family H) (o v : V) {d n : ℕ}
    (small : ∀ x, RankAtMost (L x) d) (few : Fintype.card H ≤ n)
    (sys : IsLayerSystem ((List.range (G.dist o v + 1)).map (layer G L o))) :
    G.dist o v < F d n := by
  have h := sys.length_le (d := d) (fun T hT => ?_) ((card_le_univ _).trans few)
  · rw [List.length_map, List.length_range] at h
    omega
  obtain ⟨_,term,face⟩ := mem_unionOf.mp hT
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp term
  obtain ⟨x,_,mem⟩ := mem_layer.mp face
  exact small x _ mem

def Admits (d n t : ℕ) : Prop :=
  ∃ (X W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph X)
    (L : X → Family W) (o v : X), G.dist o v = t ∧ Fintype.card W ≤ n ∧
    (∀ x, RankAtMost (L x) d) ∧
    IsLayerSystem ((List.range (t+1)).map (layer G L o))

theorem admits_lt {d n t : ℕ} (h : Admits d n t) : (t : ℝ) < F d n := by
  obtain ⟨X,W,inst,dec,G,L,o,v,rfl,few,small,sys⟩ := h
  exact_mod_cast layer_cost G L o v small few sys

theorem uniform :
    ∃ C : ℝ, ∀ d n t : ℕ, 1 ≤ d → d ≤ n → Admits d n t →
      (t : ℝ) < (2 * n : ℝ) ^ (C * √(logb 2 (2*d))) := by
  obtain ⟨C,h⟩ := length_bound
  exact ⟨C, fun d n _ hd hn ok => (admits_lt ok).trans_le (h d n hd hn)⟩

theorem asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d n t : ℕ, d₀ ≤ d → d ≤ n → Admits d n t →
      (t : ℝ) < (n : ℝ) ^ ((10 * √6 + ε) * √(logb 2 d)) := by
  intro ε pos
  obtain ⟨cut,h⟩ := asymptotic_length_bound ε pos
  exact ⟨cut, fun d n _ hd hn ok => (admits_lt ok).trans_le (h d n hd hn)⟩

#print axioms PolyhedronDiameter.Inequalities.isLabeling
#print axioms PolyhedronDiameter.polyhedron_bound
#print axioms PolyhedronDiameter.diameter_bound
#print axioms PolyhedronDiameter.asymptotic_diameter_bound
#print axioms PolyhedronDiameter.short_paths
#print axioms cycle_forced
#print axioms endpoint_forced
#print axioms layer_cost
#print axioms admits_lt
#print axioms uniform
#print axioms asymptotic
end Audit219
