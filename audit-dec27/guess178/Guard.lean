import GraphIsomorphism.Oracles.Recursion

/- A total correctness argument for a partial search.
   Use the original local-computation calculus and never answer a question. -/
noncomputable section
namespace Audit178
open Complexity GraphIsomorphism

def guarded (good : Prop) (reply : Tree → Tree) : Oracle :=
  ⟨fun _ => ¬ good, reply, fun _ => 0⟩

def lookup {Q : Type} [Coded Q] (value : Q → Tree) : Tree → Tree :=
  Function.extend enc value (fun _ => .nil)

theorem lookup_code {Q : Type} [Coded Q] (value : Q → Tree) (q : Q) :
    lookup value (enc q) = value q :=
  enc_injective.extend_apply value _ q

variable {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)]
  {f : ∀ a, β a} {price : α → ℕ} {good : α → Prop} {reply : α → Tree → Tree}

theorem trial_of_computes
    (h : Computes (fun a => guarded (good a) (reply a)) e price f) :
    ∃ trial : ∀ a, Option (β a), PTime e trial ∧
      (∀ a y, trial a = some y → y = f a) ∧
      (∀ a, good a → trial a = some (f a)) := by
  obtain ⟨attempt, efficient, leads⟩ := h
  have empty : PTime e fun a => attempt a [] :=
    efficient.pull (fun a => (a, [])) (PTree.self.node (.const .nil))
  refine ⟨fun a => (attempt a []).getRight?, empty.getRight?, ?_, ?_⟩
  · intro a y hy
    change (attempt a []).getRight? = some y at hy
    obtain ⟨_, _, _, step⟩ := leads a
    obtain done | ⟨q, _, _, ask⟩ := step []
    · rw [done] at hy
      exact (Option.some.inj hy).symm
    · rw [ask] at hy
      cases hy
  · intro a enough
    change (attempt a []).getRight? = some (f a)
    obtain ⟨_, allowed, _, step⟩ := leads a
    obtain done | ⟨q, mem, _⟩ := step []
    · rw [done]; rfl
    · have bad : ¬ good a := allowed q mem
      exact (bad enough).elim

/-- A locally failed step can use the external oracle even inside recursion.
    'more' handles the recursion rule's additional tag. -/
theorem ask_on_failure {O : α → Oracle} {q : α → Tree}
    (more : ∀ a, (O a).Extends (guarded (good a) (reply a)))
    (fails : ∀ a, ¬ good a) (query : PTime e q)
    (answer : ∀ a, enc (f a) = reply a (q a)) : Computes O e price f := by
  have ask := Computes.ask (O := fun a => guarded (good a) (reply a)) query (fun a => fails a)
  have zero : Computes (fun a => guarded (good a) (reply a)) e (fun _ => 0) f :=
    ask.recode (γ := β) (g := f) (fun a => answer a)
  exact (zero.extend more).mono fun _ => Nat.zero_le _

theorem local_check {O : α → Oracle} {q : α → Tree} {ok : α → Prop}
    (more : ∀ a, (O a).Extends (guarded (good a) (reply a)))
    (test : PDec e ok) (complete : ∀ a, good a → ok a) (query : PTime e q)
    (answer : ∀ a, enc (f a) = reply a (q a))
    (certified : Computes (fun p => O p.1) (sub e ok) (fun p => price p.1) fun p => f p.1) :
    Computes O e price f := by
  refine Computes.branch ok test certified ?_
  exact ask_on_failure (good := fun p => good p.1) (reply := fun p => reply p.1)
    (fun p => more p.1) (fun p h => p.2 (complete _ h)) query.restrict (fun p => answer p.1)

#print axioms lookup_code
#print axioms trial_of_computes
#print axioms ask_on_failure
#print axioms local_check
end Audit178
