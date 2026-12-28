import Sharp
import Mathlib.Data.Fintype.Option

/-! Changing the alphabet or labelling leaves does not require new queries. -/
noncomputable section
namespace Round140
open AaronsonAmbainis Classical Finset

abbrev box (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (p : Law X) : ProductSpace where
  Coord := I
  Value _ := X
  marginal _ := p

variable {I X Y K H : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : Law X} {q : Law Y} [Nonempty H]

theorem transfer (p : Law X) (q : Law Y) (t : QueryTree (box I X p) K)
    (e : Y → X) (f : (I → Y) → H) (D : Set (I → Y))
    (safe : ∀ x ∈ D, ∀ z ∈ D, (∀ i ∈ t.queried (e ∘ x), z i = x i) → f z = f x) :
    ∃ s : QueryTree (box I Y q) H, ∀ x : I → Y,
      s.queries x = t.queries (e ∘ x) ∧ s.rounds x = t.rounds (e ∘ x) ∧
      s.queried x = t.queried (e ∘ x) ∧ (x ∈ D → s.eval x = f x) := by
  induction t generalizing D with
  | output a =>
    by_cases h : D.Nonempty
    · obtain ⟨z,hz⟩ := h
      exact ⟨.output (f z),fun x => ⟨rfl,rfl,rfl,fun hx => safe x hx z hz (by simp [QueryTree.queried])⟩⟩
    · exact ⟨.output (Classical.arbitrary H),fun x => ⟨rfl,rfl,rfl,fun hx => (h ⟨x,hx⟩).elim⟩⟩
  | read S next ih =>
    let step (b : S → Y) : S → X := fun j => e (b j)
    let sub (b : S → Y) := {x : I → Y | x ∈ D ∧ S.restrict x = b}
    have ok (b : S → Y) : ∀ x ∈ sub b, ∀ z ∈ sub b,
        (∀ i ∈ (next (step b)).queried (e ∘ x), z i = x i) → f z = f x := by
      rintro x ⟨hx,bx⟩ z ⟨hz,bz⟩ agree
      apply safe x hx z hz
      have eq : S.restrict (e ∘ x) = step b := by rw [← bx]; rfl
      rw [QueryTree.queried,eq]
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact congrFun (bz.trans bx.symm) ⟨i,h⟩
      · exact agree i h
    choose T law using fun b => ih (step b) (sub b) (ok b)
    refine ⟨.read S T,fun x => ?_⟩
    obtain ⟨cq,cr,cu,ce⟩ := law (S.restrict x) x
    exact ⟨congrArg (S.card + ·) cq,congrArg (1 + ·) cr,congrArg (S ∪ ·) cu,
      fun hx => ce ⟨hx,rfl⟩⟩

theorem relabel (p : Law X) (q : Law Y) (t : QueryTree (box I X p) K)
    (e : Y → X) (f : (I → Y) → H)
    (safe : ∀ x z, (∀ i ∈ t.queried (e ∘ x), z i = x i) → f z = f x) :
    ∃ s : QueryTree (box I Y q) H, ∀ x : I → Y,
      s.queries x = t.queries (e ∘ x) ∧ s.rounds x = t.rounds (e ∘ x) ∧ s.eval x = f x := by
  obtain ⟨s,hs⟩ := transfer p q t e f Set.univ (fun x _ z _ => safe x z)
  exact ⟨s,fun x => ⟨(hs x).1,(hs x).2.1,(hs x).2.2.2 (Set.mem_univ x)⟩⟩

#print axioms transfer
#print axioms relabel
end Round140
end
