import Mathlib

/- The combinatorial step after assigning each interior polygon diagonal to
   one of its endpoints. In dimension three every triple at a vertex is a
   basis. Distinct vertices sharing two facets are adjacent. -/
namespace Audit219

variable {V F : Type}

private theorem complete_triple {p t : Finset F} (sub : p ⊆ t) (cap : p.card ≤ 3)
    (rich : 3 ≤ t.card) : ∃ B : Finset F, p ⊆ B ∧ B ⊆ t ∧ B.card = 3 := by
  exact Finset.exists_subsuperset_card_eq sub cap rich

/-- Complete the priorities to one incident triple at each vertex. Any completion
    preserves all layer intervals. Empty labels use the existence of intervening
    layers, singletons use the assignment, and larger labels cannot span a gap. -/
theorem planar_selection (tight priority : V → Finset F) (level : V → ℕ)
    (rich : ∀ v, 3 ≤ (tight v).card)
    (sub : ∀ v, priority v ⊆ tight v)
    (cap : ∀ v, (priority v).card ≤ 3)
    (cover : ∀ (x y : V) (i : ℕ) (f : F), f ∈ tight x → f ∈ tight y →
      level x < i → i < level y → ∃ z, level z = i ∧ f ∈ priority z)
    (levels : ∀ (x y : V) (i : ℕ), level x < i → i < level y → ∃ z, level z = i)
    (pairs : ∀ (x y : V) (S : Finset F), 2 ≤ S.card → S ⊆ tight x → S ⊆ tight y →
      level y ≤ level x + 1) :
    ∃ B : V → Finset F, (∀ v, priority v ⊆ B v ∧ B v ⊆ tight v ∧ (B v).card = 3) ∧
      ∀ (x y : V) (i : ℕ) (S : Finset F), S ⊆ B x → S ⊆ B y →
        level x ≤ i → i ≤ level y → ∃ z, level z = i ∧ S ⊆ B z := by
  have finish (v : V) := complete_triple (sub v) (cap v) (rich v)
  choose B spec using finish
  refine ⟨B, spec, ?_⟩
  intro x y i S hSx hSy hxi hiy
  by_cases eqx : level x = i
  · exact ⟨x, eqx, hSx⟩
  by_cases eqy : level y = i
  · exact ⟨y, eqy, hSy⟩
  have left : level x < i := by omega
  have right : i < level y := by omega
  have sx : S ⊆ tight x := fun _ h => (spec x).2.1 (hSx h)
  have sy : S ⊆ tight y := fun _ h => (spec y).2.1 (hSy h)
  by_cases two : 2 ≤ S.card
  · have := pairs x y S two sx sy
    omega
  by_cases empty : S.card = 0
  · obtain ⟨z, hz⟩ := levels x y i left right
    rw [Finset.card_eq_zero.mp empty]
    exact ⟨z, hz, Finset.empty_subset _⟩
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨z, hz, hf⟩ := cover x y i f (sx (Finset.mem_singleton_self _))
    (sy (Finset.mem_singleton_self _)) left right
  exact ⟨z, hz, Finset.singleton_subset_iff.mpr ((spec z).1 hf)⟩

#print axioms planar_selection

end Audit219
