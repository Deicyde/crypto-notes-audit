import Trials178

/- At a failed local test the question can consist of just the
instance. Its solution does not depend on the chain. The question
is never answered during the actual trial. -/
noncomputable section
namespace Audit178
open GraphIsomorphism Complexity Equiv PermGroups

def reply (V Ω L : Type) [Coded V] [Fintype V] [DecidableEq V] [Coded Ω] [Fintype Ω] [Coded L]
    [MulAction (Perm V) Ω] : Tree → Tree :=
  lookup fun J : Instance V Ω L => enc J.solution

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω L : α → Type}
  [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, Coded (L a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] {I : ∀ a, Instance (V a) (Ω a) (L a)}
  {good : α → Prop} {price : α → ℕ} {β : α → Type} [∀ a, Coded (β a)] {P : ∀ a, β a → Prop}

theorem solve_or_ask (hI : PTime e I)
    (more : ∀ a, (O a).Extends (guarded (good a) (reply (V a) (Ω a) (L a))))
    (step : Finds O e (fun _ => 0) fun a => Sum.elim (P a) (fun _ : Unit => ¬ good a))
    (success : Computes (fun p => O p.1.1) (sub (ext e β) fun p => P p.1 p.2)
      (fun p => price p.1.1) fun p => (I p.1.1).solution) :
    Computes O e price fun a => (I a).solution := by
  refine (step.either (c' := price) success ?_).mono fun _ => (Nat.zero_add _).le
  let Failed := With fun a (_ : Unit) => ¬good a
  exact ask_on_failure (good := fun p : Failed => good p.1.1)
    (reply := fun p => reply (V p.1.1) (Ω p.1.1) (L p.1.1))
    (q := fun p => enc (I p.1.1)) (fun p => more p.1.1) (fun p => p.2)
    (hI.pull (fun p : Failed => p.1.1) PTree.self.fst)
    fun p => (lookup_code (fun J : Instance (V p.1.1) (Ω p.1.1) (L p.1.1) => enc J.solution) (I p.1.1)).symm

#print axioms reply
#print axioms solve_or_ask
end Audit178
