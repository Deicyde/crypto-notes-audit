import Giant
import Steps
import Dispatch

/- A guarded version of Luks/OneNode.lean's Running.node. A branching
has to satisfy the original progress condition and a single giant
has to carry the original action and size certificates. -/
noncomputable section
namespace GraphIsomorphism.Luks.Running
open Complexity Equiv PermGroups Pointwise Audit178

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω L : α → Type}
  [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)]
  {R : ∀ a, Run (Perm (V a)) (Ω a)} {c : ℕ} {d t query : α → ℕ}
  (run : Running O e L R c d t query)
  {I : ∀ a, Instance (V a) (Ω a) (L a)} {chain : ∀ a, List (Labels (Ω a))}
  {f : ∀ a, Labels (Ω a)} {good : α → Prop}

include run

theorem certified (schreier : Schreier) (hI : PTime e I)
    (hchain : PTime e fun a => f a :: chain a)
    (node : ∀ a, IsNode (R a) (I a).group (I a).window (f a :: chain a))
    (fits : ∀ a, d a ≤ t a)
    (step : Finds O e (fun _ => 0) fun a =>
      NextStep (R a) c (d a) (I a).group (I a).window (f a) (chain a)) :
    Computes O e (fun a => price c (d a) (query a + 1) (I a) (f a :: chain a) - 1)
      fun a => (I a).solution := by
  have ⟨_, hΩ, act, _⟩ := run.effective
  refine (step.either (c' := fun a => price c (d a) (query a + 1) (I a) (f a :: chain a) - 1) ?_ ?_).mono
    fun _ => (Nat.zero_add _).le
  · let Branched := With fun a (s : Subgroup (Perm (V a)) × List (Labels (Ω a))) =>
      Branching (R a) c (d a) (I a).group (I a).window (f a :: chain a) s.1 s.2
    exact branching (run.pull (fun p : Branched => p.1.1) PTree.self.fst) (H := fun p => p.1.2.1)
      (chain' := fun p => p.1.2.2) (by polytime) (by polytime) (by polytime) (fun p => node p.1.1) fun p => p.2
  · let AtGiant := With fun a (parts : Finset (Finset (Finset (Finset (Ω a))))) =>
      OneGiant (d a) (I a).group (blocks (I a).window (f a)) parts
    exact at_giant_of_budget (run.pull (fun p : AtGiant => p.1.1) PTree.self.fst) (parts := fun p => p.1.2)
      (by polytime) (by polytime) (fun p => node p.1.1) (fun p => p.2) schreier (by polytime) (by polytime)
      fun p => fits p.1.1

theorem guarded_node (schreier : Schreier) (hd : PTime e d) (hI : PTime e I) (hchain : PTime e chain)
    (node : ∀ a, IsNode (R a) (I a).group (I a).window (chain a)) (ne : ∀ a, chain a ≠ [])
    (more : ∀ a, (O a).Extends (guarded (good a) (reply (V a) (Ω a) (L a))))
    (fits : ∀ a, d a ≤ t a)
    (top : ∀ a f rest, Admitted (R a) (I a).group (I a).window (f :: rest) →
      good a → Tame c (d a) (Fintype.card (Ω a)) (induced (I a).group (blocks (I a).window f))) :
    Computes O e (fun a => price c (d a) (query a + 1) (I a) (chain a) - 1)
      fun a => (I a).solution := by
  have ⟨_, hΩ, act, _⟩ := run.effective
  choose head rest eq using fun a => List.exists_cons_of_ne_nil (ne a)
  obtain rfl := funext eq
  have step := tryStep (O := O) (good := good) (G := fun a => (I a).group)
    (W := fun a => (I a).window) (f := head) (chain := rest)
    hΩ act (by polytime) (by polytime) (PTree.fst hchain) (PTree.snd hchain) hd node
    (fun a => top a _ _ (node a).toAdmitted) run.two run.time
  refine solve_or_ask hI more step ?_
  let Success := With fun a => NextStep (R a) c (d a) (I a).group (I a).window (head a) (rest a)
  exact certified (run.pull (fun p : Success => p.1.1) PTree.self.fst) schreier
    (I := fun p => I p.1.1) (f := fun p => head p.1.1) (chain := fun p => rest p.1.1)
    (hI.pull _ PTree.self.fst) (hchain.pull _ PTree.self.fst) (fun p => node p.1.1)
    (fun p => fits p.1.1) ⟨fun p => p.1.2,PTime.computes PTree.self.snd,fun p => p.2⟩

#print axioms certified
#print axioms guarded_node
end GraphIsomorphism.Luks.Running
