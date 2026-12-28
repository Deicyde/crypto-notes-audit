import Mathlib

/- Checked after the pinned Groups/Grushko.lean by reduction.py. -/
namespace Audit142
open Monoid Monoid.Coprod

/-- Only the free subgroup witness and the finite generation of A are needed. -/
theorem exclude {A H : Type} [Group A] [Group H] [Group.FG A]
    (free : ∃ f : FreeGroup (Fin 2) →* H, Function.Injective f)
    (e : Nonempty (A ∗ H ≃* A)) : False := by
  obtain ⟨f, inj⟩ := free
  letI : Nontrivial H := inj.nontrivial
  exact (FourSphere.isEmpty_coprod_mulEquiv A H).false e.some

/-- Even a surjection in the indicated direction is impossible. -/
theorem no_quotient {A H : Type} [Group A] [Group H] [Group.FG A]
    (free : ∃ f : FreeGroup (Fin 2) →* H, Function.Injective f)
    (p : A →* A ∗ H) : ¬Function.Surjective p := by
  intro surj
  obtain ⟨f, inj⟩ := free
  letI : Nontrivial H := inj.nontrivial
  have : Group.FG (A ∗ H) := Group.fg_of_surjective (f := p) surj
  have : Group.FG H := Group.fg_of_surjective (Coprod.snd_surjective (M := A))
  have le := (FourSphere.rank_add_rank_le_rank_coprod A H).trans (Group.rank_le_of_surjective p surj)
  have := Group.rank_pos H
  omega

/-- A recognition predicate between the two tests decides the word problem
on the constructed outputs. The subgroup witness can depend on the word. -/
theorem sandwich {W X A : Type} [Group A] [Group.FG A] (map : W → X)
    (one : W → Prop) (pl same homotopy : X → Prop)
    (lower : ∀ x, pl x → same x) (upper : ∀ x, same x → homotopy x)
    (trivial : ∀ w, one w → pl (map w))
    (other : ∀ w, ¬one w → ∃ (H : Type) (_ : Group H),
       (∃ f : FreeGroup (Fin 2) →* H, Function.Injective f) ∧
       (homotopy (map w) → Nonempty (A ∗ H ≃* A))) :
    ∀ w, one w ↔ same (map w) := by
  intro w
  refine ⟨fun h => lower _ (trivial w h), fun h => ?_⟩
  by_contra nontrivial
  obtain ⟨H, inst, free, invariant⟩ := other w nontrivial
  exact exclude free (invariant (upper _ h))

#print axioms FourSphere.Grushko.Rigid.rank_add_rank_le
#print axioms FourSphere.rank_add_rank_le_rank_coprod
#print axioms FourSphere.isEmpty_coprod_mulEquiv
#print axioms exclude
#print axioms no_quotient
#print axioms sandwich

end Audit142
