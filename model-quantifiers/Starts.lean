import Std

/-!
An arbitrary deterministic configuration graph. The accepting runs are finite.
There may be any set of starts, and rejecting runs may be infinite. The certificate
is a bit per configuration, with all designated starts fixed simultaneously.
-/
namespace StartAudit

inductive Action (C : Type)
  | go : C → Action C
  | accept
  | reject

variable {C : Type} (D : C → Action C)

inductive Reaches : C → Prop
  | now {x} : D x = .accept → Reaches x
  | later {x y} : D x = .go y → Reaches y → Reaches x

def Consistent (label : C → Bool) :=
  (∀ x y, D x = .go y → label x = label y) ∧ (∀ x, D x = .accept → label x = false)

/-- For a fixed input, use all (state, cell) pairs as C. Restrict the
initial predicate to the states allowed at the first input cell. -/
theorem all_starts (initial : C → Prop) :
    (¬ ∃ x, initial x ∧ Reaches D x) ↔
    ∃ label : C → Bool, Consistent D label ∧ ∀ x, initial x → label x = true := by
  classical
  constructor
  · intro none
    let label := fun x => if Reaches D x then false else true
    refine ⟨label, ⟨?_, ?_⟩, ?_⟩
    · intro x y step
      have same : Reaches D x ↔ Reaches D y := by
        constructor
        · intro run
          cases run with
          | now h => cases step.symm.trans h
          | later h r => cases step.symm.trans h; exact r
        · exact fun r => .later step r
      simp only [label, same]
    · intro x h
      exact ite_eq_left (.now h)
    · intro x hx
      exact ite_eq_right fun run => none ⟨x, hx, run⟩
  · rintro ⟨label, good, starts⟩ ⟨x, hx, run⟩
    have zero (y : C) (h : Reaches D y) : label y = false := by
      induction h with
      | now stop => exact good.2 _ stop
      | later step _ ih => exact (good.1 _ _ step).trans ih
    cases (starts x hx).symm.trans (zero x run)

#print axioms all_starts

end StartAudit
