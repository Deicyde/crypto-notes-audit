import Planar

/- Each job is a pair (facet, strictly intermediate layer). The candidate
   endpoints lie in that layer. Planarity gives the hypothesis on every
   subfamily, since different layers have disjoint vertex sets. -/
namespace Audit219
open Finset
variable {V F J : Type} [DecidableEq V] [Fintype J]

theorem assign (ends : J → Finset V)
    (sparse : ∀ s : Finset J, s.card ≤ 3 * (s.biUnion ends).card) :
    ∃ place : J → V, (∀ j, place j ∈ ends j) ∧
      ∀ v, (univ.filter fun j => place j = v).card ≤ 3 := by
  classical
  let seats (j : J) := ends j ×ˢ (univ : Finset (Fin 3))
  have hall (s : Finset J) : s.card ≤ (s.biUnion seats).card := by
    have eq : s.biUnion seats = s.biUnion ends ×ˢ (univ : Finset (Fin 3)) := by
      ext
      simp [seats]
    rw [eq, card_product, card_univ, Fintype.card_fin, mul_comm]
    exact sparse s
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' seats).mp hall
  refine ⟨fun j => (f j).1, fun j => (mem_product.mp (hf j)).1, fun v => ?_⟩
  let p := univ.filter fun j => (f j).1 = v
  have sub : p.image f ⊆ ({v} : Finset V) ×ˢ (univ : Finset (Fin 3)) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hj).2, mem_univ _⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ inj, card_product, card_singleton, one_mul, card_univ,
    Fintype.card_fin] at h
  exact h

theorem planar (tight : V → Finset F) (level : V → ℕ) (facet : J → F)
    (atLevel : J → ℕ) (ends : J → Finset V)
    (data : ∀ j, ∀ v ∈ ends j, level v = atLevel j ∧ facet j ∈ tight v)
    (sparse : ∀ s : Finset J, s.card ≤ 3 * (s.biUnion ends).card)
    (jobs : ∀ (x y : V) (i : ℕ) (f : F), f ∈ tight x → f ∈ tight y →
      level x < i → i < level y → ∃ j, atLevel j = i ∧ facet j = f)
    (rich : ∀ v, 3 ≤ (tight v).card)
    (levels : ∀ (x y : V) (i : ℕ), level x < i → i < level y → ∃ z, level z = i)
    (pairs : ∀ (x y : V) (S : Finset F), 2 ≤ S.card → S ⊆ tight x → S ⊆ tight y →
      level y ≤ level x + 1) :
    ∃ B : V → Finset F, (∀ v, B v ⊆ tight v ∧ (B v).card = 3) ∧
      ∀ (x y : V) (i : ℕ) (S : Finset F), S ⊆ B x → S ⊆ B y →
        level x ≤ i → i ≤ level y → ∃ z, level z = i ∧ S ⊆ B z := by
  classical
  obtain ⟨place, atEnd, size⟩ := assign ends sparse
  let priority (v : V) := (univ.filter fun j => place j = v).image facet
  have sub (v) : priority v ⊆ tight v := by
    intro f hf
    obtain ⟨j, h, rfl⟩ := mem_image.mp hf
    obtain rfl := (mem_filter.mp h).2
    exact (data j _ (atEnd j)).2
  have cap (v) : (priority v).card ≤ 3 := card_image_le.trans (size v)
  have cover (x y : V) (i : ℕ) (f : F) (hx : f ∈ tight x) (hy : f ∈ tight y)
      (lo : level x < i) (hi : i < level y) : ∃ z, level z = i ∧ f ∈ priority z := by
    obtain ⟨j, eq, rfl⟩ := jobs x y i f hx hy lo hi
    exact ⟨place j, (data j _ (atEnd j)).1.trans eq,
      mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
  obtain ⟨B, hB, ok⟩ := planar_selection tight priority level rich sub cap cover levels pairs
  exact ⟨B, fun v => (hB v).2, ok⟩

#print axioms assign
#print axioms planar
end Audit219
