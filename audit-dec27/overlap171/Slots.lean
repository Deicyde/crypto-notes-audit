import Std

namespace Overlap171

/- Group slots by their distinct variable supports. A tag encodes the
order and the signs relative to a fixed enumeration of each support. -/
variable {I R A : Type} (support : I → R) (pick : R → I) (bad : R → R → Prop)

/-- Direct specialization of the overlap predicate to ordered clauses. -/
def Overlap (tag : I → A) : Prop :=
  ∀ i j, (support i, tag i) ≠ (support j, tag j) → ¬bad (support i) (support j)

/-- For k > q a support conflicts with itself. Hence one ordered tag is
forced on all its occurrences, and different supports cannot conflict. -/
theorem separate (sectionLaw : ∀ r, support (pick r) = r)
    (self : ∀ r, bad r r) (tag : I → A) :
    Overlap support bad tag ↔
      (∀ r s, bad r s → r = s) ∧ (∀ i, tag i = tag (pick (support i))) := by
  constructor
  · intro h
    constructor
    · intro r s edge
      by_cases same : r = s
      · exact same
      have diff : (support (pick r), tag (pick r)) ≠ (support (pick s), tag (pick s)) := by
        intro e
        exact same (by simpa only [sectionLaw] using congrArg Prod.fst e)
      exact False.elim (h _ _ diff (by simpa only [sectionLaw] using edge))
    · intro i
      by_cases same : tag i = tag (pick (support i))
      · exact same
      have diff : (support i, tag i) ≠ (support (pick (support i)), tag (pick (support i))) :=
        fun e => same (congrArg Prod.snd e)
      exact False.elim (h _ _ diff (by rw [sectionLaw]; exact self _))
  · rintro ⟨edges, same⟩ i j different edge
    have eq := edges _ _ edge
    have tags : tag i = tag j := (same i).trans ((congrArg (tag ∘ pick) eq).trans (same j).symm)
    exact different (Prod.ext eq tags)

/-- The two inverse laws for the conditional tag distribution. -/
theorem tag_bijection (sectionLaw : ∀ r, support (pick r) = r)
    (self : ∀ r, bad r r) (edges : ∀ r s, bad r s → r = s) :
    (∀ f : R → A, Overlap support bad (f ∘ support) ∧ (f ∘ support) ∘ pick = f) ∧
    (∀ tag : I → A, Overlap support bad tag → (tag ∘ pick) ∘ support = tag) := by
  constructor
  · intro f
    refine ⟨(separate support pick bad sectionLaw self _).2 ⟨edges, ?_⟩, ?_⟩
    · intro i
      exact congrArg f (sectionLaw (support i)).symm
    · funext r
      exact congrArg f (sectionLaw r)
  · intro tag legal
    funext i
    exact ((separate support pick bad sectionLaw self _).1 legal).2 i |>.symm

/-- Each distinct ordered clause counted by the variable filter is
exactly the tagged copy of a support containing that variable. -/
theorem degree_filter (sectionLaw : ∀ r, support (pick r) = r)
    (self : ∀ r, bad r r) (tag : I → A) (legal : Overlap support bad tag)
    (occurs : R → Prop) (r : R) (a : A) :
    (∃ i, (support i, tag i) = (r, a) ∧ occurs (support i)) ↔
      a = tag (pick r) ∧ occurs r := by
  constructor
  · rintro ⟨i, he, member⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨((separate support pick bad sectionLaw self _).1 legal).2 i, member⟩
  · rintro ⟨rfl, mem⟩
    exact ⟨pick r, Prod.ext (sectionLaw r) rfl, (sectionLaw r).symm ▸ mem⟩

#print axioms separate
#print axioms tag_bijection
#print axioms degree_filter

end Overlap171
