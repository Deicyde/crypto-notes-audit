import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import DenseCore

/-! For the same number of clauses and variables, the threshold
of two occurrences per variable cannot be raised to three. -/

namespace Dense163
open Finset

variable {n : ℕ} (F : Formula (Fin n) (Fin n))

/-- Each variable has three distinct places where it occurs.
The sign at each place is unrestricted. -/
def ThreeOccurrences : Prop :=
  ∀ v : Fin n, ∃ g : Pos → Fin n × Pos, Function.Injective g ∧
    ∀ p, (F (g p).1 (g p).2).1 = v

/-- A matching exists even if a clause is allowed to repeat a variable.
Count the three occurrences of each variable outside the neighborhood
of S. They must all lie outside S. -/
theorem three_implies_sat (many : ThreeOccurrences F) : Sat F := by
  classical
  choose g inj reads using many
  let pos (vp : Fin n × Pos) := g vp.1 vp.2
  have one : Function.Injective pos := by
    rintro ⟨v,p⟩ ⟨u,q⟩ (e : g v p = g u q)
    have vu : v = u := by rw [← reads v p,e,reads]
    subst u
    exact congrArg (Prod.mk v) (inj v e)
  let vars (i : Fin n) : Finset (Fin n) := univ.image fun p => (F i p).1
  have hall (s : Finset (Fin n)) : s.card ≤ (s.biUnion vars).card := by
    have bound : ((s.biUnion vars)ᶜ ×ˢ (univ : Finset Pos)).card ≤
        (sᶜ ×ˢ (univ : Finset Pos)).card := by
      apply Finset.card_le_card_of_injOn pos _ one.injOn
      rintro ⟨v,p⟩ mem
      have absent := Finset.mem_compl.mp (Finset.mem_product.mp mem).1
      refine Finset.mem_product.mpr ⟨Finset.mem_compl.mpr ?_, Finset.mem_univ _⟩
      intro inside
      apply absent
      exact Finset.mem_biUnion.mpr ⟨(g v p).1,inside,
        Finset.mem_image.mpr ⟨(g v p).2,Finset.mem_univ _,reads v p⟩⟩
    have hs : s.card ≤ n := by simpa using s.card_le_univ
    have hv : (s.biUnion vars).card ≤ n := by simpa using (s.biUnion vars).card_le_univ
    simp only [Finset.card_product, Finset.card_compl, Finset.card_univ, Pos, Fintype.card_fin] at bound
    omega
  obtain ⟨f,distinct,belongs⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' vars).mp hall
  have pick (i : Fin n) : ∃ p, (F i p).1 = f i := by
    obtain ⟨p,_,e⟩ := Finset.mem_image.mp (belongs i)
    exact ⟨p,e⟩
  choose p correct using pick
  exact matching_suffices F p fun i j e => distinct ((correct i).symm.trans (e.trans (correct j)))

#print axioms three_implies_sat
end Dense163
