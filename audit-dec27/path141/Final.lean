noncomputable section
namespace TractableCSP.PathTest
open Classical

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
  {Γ : ConstraintLanguage D} (I : Instance Γ V) (m d : ℕ)

def passesAt (Z : Set (Partial V D)) (z : Partial V D) :=
  ∀ p : ℕ, p.Prime → p ≤ d → Extendable (ZMod p) m Z z

def finalSet := rounds I m d (partialSolutions m I).ncard

theorem maximal (Z : Set (Partial V D)) (sub : Z ⊆ partialSolutions m I)
    (pass : ∀ z ∈ Z, passesAt m d Z z) (j : ℕ) : Z ⊆ rounds I m d j := by
  induction j with
  | zero => exact sub
  | succ j ih =>
    rw [rounds,Function.iterate_succ_apply']
    intro z hz
    refine ⟨ih hz,fun p hp bound => ?_⟩
    obtain ⟨μ,h⟩ := pass z hz p hp bound
    exact ⟨μ,h.marginal,fun y size out => h.support y size (fun e => out (ih e)),h.fixes⟩

theorem greatest :
    finalSet I m d ⊆ partialSolutions m I ∧
    prune (passesAt m d) (finalSet I m d) = finalSet I m d ∧
    ∀ Z ⊆ partialSolutions m I, (∀ z ∈ Z, passesAt m d Z z) → Z ⊆ finalSet I m d :=
  ⟨iterate_prune_subset _, deletion_stops le_rfl, fun Z sub pass => maximal I m d Z sub pass _⟩

theorem accepts_solution (existsSol : HasSolution I) : Accepts m d I := by
  obtain ⟨s,sol⟩ := existsSol
  let Z : Set (Partial V D) := {z | (vars z).card ≤ m ∧ Contains s z}
  have sub : Z ⊆ partialSolutions m I := by
    rintro z ⟨size,piece⟩
    refine ⟨size,fun c mem t values => ?_⟩
    obtain rfl : t = fun j => s (c.2 j) := funext fun j => by simpa [values j] using piece (c.2 j)
    exact sol c mem
  have pass : ∀ z ∈ Z, passesAt m d Z z := by
    rintro z ⟨_,piece⟩ p _ _
    refine ⟨fun y => if Contains s y then 1 else 0, fitTogether_single s 1,
      fun y size out => ite_eq_right fun h => out ⟨size,h⟩, ite_eq_left piece,
      fun y same other => ite_eq_right fun h => other ?_⟩
    rw [← contains_iff.1 h, same, contains_iff.1 piece]
  have nonempty : Z.Nonempty := by
    refine ⟨fun _ => none, ?_, ?_⟩
    · simp [vars]
    · simp [Contains,vars]
  exact ⟨(partialSolutions m I).ncard, (greatest I m d).2.1,
    nonempty.mono ((greatest I m d).2.2 Z sub pass)⟩

#print axioms maximal
#print axioms greatest
#print axioms accepts_solution
end TractableCSP.PathTest

namespace Path141
open TractableCSP TractableCSP.PathTest

theorem separation {k : ℕ} (hk : 3 ≤ k) (m d : ℕ) (large : k+1 ≤ m) (two : 2 ≤ d) :
    Accepts k d (game hk) ∧ Accepts m d (game hk) ∧
    zeroLeaves ∈ finalSet (game hk) k d ∧ zeroLeaves ∉ finalSet (game hk) m d ∧
    ¬ ∃ s, good (game hk) s ∧ Contains s zeroLeaves := by
  refine ⟨accepts_solution _ _ _ (solvable hk), accepts_solution _ _ _ (solvable hk),
    (gap hk d two).2.2.2.2.2.1 _, ?_, impossible hk⟩
  obtain ⟨sub,fixed,_⟩ := greatest (game hk) m d
  exact fun e => first_higher hk m d large two
    (maximal _ _ _ _ sub (fun z h => (fixed.ge h).2) 1 e)

#print axioms separation
end Path141
end
