noncomputable section
namespace TractableCSP.PathTest
open Finset Classical

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
  {Γ : ConstraintLanguage D} (I : Instance Γ V) (T : Finset V) (g : Finset V → V → D)

def good (s : V → D) := ∀ c ∈ I, (fun j => s (c.2 j)) ∈ Γ.rel c.1

/-- Retain the special tuple along with every piece of every solution. -/
def core : Set (Partial V D) :=
  {z | z = target T g ∨ ((vars z).card ≤ T.card ∧ ∃ s, good I s ∧ Contains s z)}

omit [Fintype D] in
theorem initial (hz : target T g ∈ partialSolutions T.card I) :
    core I T g ⊆ partialSolutions T.card I := by
  rintro z (rfl | ⟨size, s, solves, piece⟩)
  · exact hz
  · refine ⟨size, fun c mem t values => ?_⟩
    obtain rfl : t = fun j => s (c.2 j) := funext fun j => by simpa [values j] using piece (c.2 j)
    exact solves c mem

variable (a b : D)
  (cube : ∀ S ⊆ T, ∀ v ∈ T, g S v = raw a b S v)
  (sol : ∀ S ⊆ T, S ≠ ∅ → good I (g S))

include cube sol in
theorem passes (R : Type) [CommRing R] {Z : Set (Partial V D)} (sub : core I T g ⊆ Z)
    {z} (mem : z ∈ core I T g) : Extendable R T.card Z z := by
  rcases mem with rfl | ⟨_,s,works,piece⟩
  · exact fixing a b T g cube Z (sub (Or.inl rfl))
      (fun S subT ne _ size h => sub (Or.inr ⟨size,g S,sol S subT ne,h⟩))
  · refine ⟨fun y => if Contains s y then 1 else 0, fitTogether_single s 1,
      fun y size outside => ite_eq_right fun h => outside (sub (Or.inr ⟨size,s,works,h⟩)),
      ite_eq_left piece, fun y same other => ite_eq_right fun h => other ?_⟩
    rw [← contains_iff.1 h, same, contains_iff.1 piece]

/-- The literal family after j rounds of Algorithm 1. -/
def rounds (k d j : ℕ) : Set (Partial V D) :=
  (prune (fun Z z => ∀ p : ℕ, p.Prime → p ≤ d → Extendable (ZMod p) k Z z))^[j]
    (partialSolutions k I)

include cube sol in
theorem all_rounds (hz : target T g ∈ partialSolutions T.card I) (d j : ℕ) :
    target T g ∈ rounds I T.card d j := by
  suffices core I T g ⊆ rounds I T.card d j from this (Or.inl rfl)
  induction j with
  | zero => exact initial I T g hz
  | succ j ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact fun _ h => ⟨ih h,fun p _ _ => passes I T g a b cube sol (ZMod p) ih h⟩

#print axioms initial
#print axioms passes
#print axioms all_rounds
end TractableCSP.PathTest
end
