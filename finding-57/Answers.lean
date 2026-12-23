import Std

/- Core of the row-to-answer transfer in Note 177.
   Interpret Rare j E as Pr(E) ≤ (2/(LM))^j under ANY fixed row law.
   Only the empty-event and subset rules for this bound are needed.
   The set of requested vertices can depend on the entire row. -/
namespace AnswerTransfer

variable {V J : Type}
abbrev Row (V J : Type) := V → J × Nat

/-- A prescription on copies. The successor field, if any, may restrict
the event further. The predicate requested may depend on x. -/
def Matches (requested : Row V J → V → Prop) (gap : V → Nat)
    (T : List (V × J)) (target : V × J → Nat) (x : Row V J) : Prop :=
  ∀ c ∈ T, requested x c.1 ∧ (x c.1).1 = c.2 ∧ (x c.1).2 + gap c.1 = target c

theorem transfer (Rare : Nat → (Row V J → Prop) → Prop)
    (empty : ∀ j, Rare j (fun _ => False))
    (sub : ∀ j A B, (∀ x, A x → B x) → Rare j B → Rare j A)
    (new : V → Prop) (requested : Row V J → V → Prop)
    (fresh : ∀ x v, requested x v → new v)
    (cap : ∀ vs : List V, vs.Nodup → (∀ v ∈ vs, new v) →
      ∀ x₀ : Row V J, Rare vs.length (fun x => ∀ v ∈ vs, x v = x₀ v))
    (gap : V → Nat) (T : List (V × J)) (distinct : T.Nodup)
    (target : V × J → Nat) (event : Row V J → Prop)
    (requires : ∀ x, event x → Matches requested gap T target x) :
    Rare T.length event := by
  by_cases h : ∃ x, event x
  · obtain ⟨x₀, hx₀⟩ := h
    have match₀ := requires x₀ hx₀
    have unique : (T.map Prod.fst).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ distinct
      intro a b ha hb ne same
      apply ne
      exact Prod.ext same (by rw [← (match₀ a ha).2.1, ← (match₀ b hb).2.1, same])
    have outside : ∀ v ∈ T.map Prod.fst, new v := by
      intro v hv
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
      exact fresh _ _ (match₀ c hc).1
    have bounded := cap _ unique outside x₀
    rw [List.length_map] at bounded
    refine sub _ _ _ ?_ bounded
    intro x hx v hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    have h₁ := requires x hx c hc
    have h₂ := match₀ c hc
    exact Prod.ext (h₁.2.1.trans h₂.2.1.symm)
      (Nat.add_right_cancel (h₁.2.2.trans h₂.2.2.symm))
  · exact sub _ _ _ (fun x hx => h ⟨x,hx⟩) (empty _)

#print axioms transfer
end AnswerTransfer
