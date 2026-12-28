noncomputable section
namespace TractableCSP.PathTest
open Finset Classical

variable {V D R : Type} [Fintype V] [DecidableEq V] [Fintype D] [CommRing R]
  {k : ℕ} {Z : Set (Partial V D)} {z start : Partial V D} {μ : Partial V D → R}

/-- Instructions for sliding a fixed partial assignment to a contradiction.
Only the rows in the starting family Z enter the two local tests. -/
inductive Blocked (k : ℕ) (Z : Set (Partial V D)) : Partial V D → Prop
  | absent {w} (small : (vars w).card ≤ k) (missing : w ∉ Z) : Blocked k Z w
  | step {w} (small : (vars w).card < k) (v : V) (fresh : w v = none) (a : D)
      (unique : ∀ y, vars y = vars w → ∀ b c, assign y v b ∈ Z → assign y v c ∈ Z → b = c)
      (next : ∀ b, assign w v b ∈ Z → b = a)
      (rest : Blocked k Z (assign w v a)) : Blocked k Z w
  | drop {w} (small : (vars w).card < k) (v : V) (fresh : w v = none) (a : D)
      (rest : Blocked k Z w) : Blocked k Z (assign w v a)

theorem no_mass [Nontrivial R] (h : SolvesSystem k Z start μ) (blocked : Blocked k Z z) :
    ¬ FixedAt μ z := by
  induction blocked with
  | absent small missing => exact fun fixed => missing (contained h small fixed)
  | step small _ fresh _ unique next _ ih =>
    exact fun fixed => ih (force h small fresh fixed unique next)
  | drop small _ fresh _ _ ih => exact fun fixed => ih (forget h small fresh fixed)

theorem no_extension (R : Type) [CommRing R] [Nontrivial R] (blocked : Blocked k Z z) :
    ¬ Extendable R k Z z := by
  rintro ⟨_,h⟩
  exact no_mass h blocked h.fixes

theorem first_round {Γ : ConstraintLanguage D} (I : Instance Γ V) {d : ℕ} (two : 2 ≤ d)
    (blocked : Blocked k (partialSolutions k I) z) : z ∉ rounds I k d 1 :=
  fun h => no_extension (ZMod 2) blocked (h.2 2 Nat.prime_two two)

#print axioms no_mass
#print axioms no_extension
#print axioms first_round
end TractableCSP.PathTest
end
