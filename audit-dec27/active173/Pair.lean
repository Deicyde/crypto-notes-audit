import Budgets
import Different

/- Two witnesses of the very same formal interface. Both give the
separations, and they are equal in every reduction budget, yet even
a common assignment can have different sets of accepted numbers. -/
namespace Active173
open Complexity DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
open ArithCheck173
open scoped FirstOrder

def Solutions (P : Arithmetic.Formula 2) (α : ℕ → Prop) (a : ℕ) :=
  {x : ℕ // Holds α P ![a,x]}

theorem num_solutions {P : Arithmetic.Formula 2} {η : Family}
    (e : ∀ α a x, Holds α P ![a,x] ↔ FalseClause η α a x) (α : ℕ → Prop) (a : ℕ) :
    Nat.card (Solutions P α a) = Nat.card (Accepted η α a) :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun x => e α a x))

def Separates (d : ℕ) (P : Arithmetic.Formula 2) (φ : Arithmetic.Formula 1) : Prop :=
  FalseClauseProblem d P φ ∧
    (T₂ (d+2) ⊨ᵇ ∀' φ) ∧ ¬(T₂ (d+1) ⊨ᵇ ∀' φ) ∧
    ProvesTotal (d+2) P ∧ ¬ProvesTotal (d+1) P ∧ Hard P d

def More (d : ℕ) (P R : Arithmetic.Formula 2) : Prop :=
  ∀ (a : ℕ), 0 < a →
    (∃ x, Holds (fun _ => True) R ![a,x] ∧ ¬Holds (fun _ => True) P ![a,x]) ∧
    ∀ α, Nat.card (Solutions P α a) * cap a ^ (1024^(d+1) - 6*(d+2)) <
      Nat.card (Solutions R (fun _ => True) a)

theorem two (d : ℕ) :
    ∃ P φ R ψ, Chosen d P φ ∧ Realization d R ψ ∧
      Separates d P φ ∧ Separates d R ψ ∧
      (∀ (M : Type) [Numbers M] (α : M → Prop) (a x : M),
        Sat α P ![a,x] → Sat α R ![a,x]) ∧
      (∀ a Q k, (Nonempty (Reduction P a Q k) ↔ Nonempty (Reduction R a Q k)) ∧
        ∀ b, FixedP P a Q k b ↔ FixedP R a Q k b) ∧
      (∀ e, d = e+1 → More e P R) := by
  obtain ⟨P,φ,h⟩ := choose_guarded d
  obtain ⟨R,ψ,g⟩ := precise_problem d
  refine ⟨P,φ,R,ψ,h,g,⟨h.problem,h.strict.1,h.strict.2,h.total,h.lower,h.hard⟩,
    ⟨g.problem,g.strict.1,g.strict.2,g.total,g.lower,simultaneous g⟩,?_,equal_budgets h g,?_⟩
  · intro M _ α a x hx
    exact (g.overModel M α a x).mpr (accept_subset d ((h.overModel M α a x).mp hx))
  · rintro e rfl a ha
    constructor
    · obtain ⟨x,big,little⟩ := different e ha
      exact ⟨x,(g.overNat _ _ _).mpr big,fun yes => little ((h.overNat _ _ _).mp yes)⟩
    · intro α
      rw [num_solutions h.overNat,num_solutions g.overNat]
      exact answer_gap e ha α

theorem example_size :
    ∃ P φ R ψ, Chosen 1 P φ ∧ Realization 1 R ψ ∧
      (∀ α, Nat.card (Solutions P α 1) ≤ 56760) ∧
      2^6000 < Nat.card (Solutions R (fun _ => True) 1) := by
  obtain ⟨P,φ,R,ψ,h,g,_⟩ := two 1
  refine ⟨P,φ,R,ψ,h,g,fun α => ?_,?_⟩
  · rw [num_solutions h.overNat]
    exact (few _ _ (by decide : 0 < 1)).trans_eq ((exact_size 1 1).1.trans one_point.1)
  · rw [num_solutions g.overNat]
    exact first_bound.trans ((Nat.lt_succ_self _).trans_le
      (endpoint_answers (etaFamily 0) (by decide : 0 < 1)))

theorem interface_does_not_specify_graph (d : ℕ) :
    ¬∀ P φ, FalseClauseProblem (d+1) P φ →
      ∀ α a x, Holds α P ![a,x] ↔ FalseClause (etaFamily (d+1)) α a x := by
  intro exactness
  obtain ⟨P,φ,R,ψ,h,g,_,_,_,_,sep⟩ := two (d+1)
  obtain ⟨x,hx,no⟩ := (sep d rfl 1 (by decide)).1
  exact no ((exactness P φ h.problem _ _ _).mpr ((g.overNat _ _ _).mp hx))

#print axioms num_solutions
#print axioms two
#print axioms example_size
#print axioms interface_does_not_specify_graph
end Active173
