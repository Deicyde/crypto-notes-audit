import Std

/-!
The program-index step in Promises.md, separate from the topological construction.
Programs take a pair of natural numbers. The assumptions on an enumeration state
that two programs may be simulated in parallel and a universal diagonal
halting test may be simulated. CE means acceptance by some program.

The output family F is already supplied. To apply the theorems, one must
separately justify computability of F, its topological specification, and
enumerability of the indicated searches. No source proof is imported here.
-/

namespace Note142

structure Programs where
  runs : Nat → Nat → Nat → Prop
  parallel : ∀ i j, ∃ k, ∀ e x, runs k e x ↔ runs i e x ∨ runs j e x
  universal : ∃ u, ∀ e x, runs u e x ↔ runs x x x

def Programs.CE (M : Programs) (p : Nat → Nat → Prop) : Prop :=
  ∃ i, ∀ e x, M.runs i e x ↔ p e x

variable {M : Programs} {O : Type} {F : Nat → Nat → Nat → O}
  {yes bad : O → Prop}

/-- Choose one program index that avoids the bad event at every input.
    The parameter of the desired search may itself be the index. -/
theorem avoid
    (correct : ∀ i e x, yes (F i e x) ↔ M.runs i e x)
    (safe : ∀ z, yes z → ¬bad z)
    (violations : M.CE fun e x => bad (F e e x))
    {p : Nat → Nat → Prop} (search : M.CE p) :
    ∃ i, ∀ x, (yes (F i i x) ↔ p i x) ∧ ¬bad (F i i x) := by
  obtain ⟨a, ha⟩ := search
  obtain ⟨b, hb⟩ := violations
  obtain ⟨i, hi⟩ := M.parallel a b
  refine ⟨i, fun x => ?_⟩
  have h : yes (F i i x) ↔ p i x ∨ bad (F i i x) :=
    (correct i i x).trans ((hi i x).trans (or_congr (ha i x) (hb i x)))
  have good : ¬bad (F i i x) := fun hbad => safe _ (h.mpr (.inr hbad)) hbad
  exact ⟨h.trans (or_iff_left good), good⟩

/-- On this one family of promised outputs, the negative instances cannot
    even be semidecided. The program in the last clause ignores its first input. -/
theorem hard_negatives
    (correct : ∀ i e x, yes (F i e x) ↔ M.runs i e x)
    (safe : ∀ z, yes z → ¬bad z)
    (violations : M.CE fun e x => bad (F e e x)) :
    ∃ i, (∀ x, (yes (F i i x) ↔ M.runs x x x) ∧ ¬bad (F i i x)) ∧
      ¬M.CE (fun _ x => ¬yes (F i i x)) := by
  obtain ⟨i, hi⟩ := avoid correct safe violations
    (p := fun _ x => M.runs x x x) M.universal
  refine ⟨i, hi, ?_⟩
  rintro ⟨j, hj⟩
  have h := (hi j).1.trans (hj j j)
  have hn : ¬yes (F i i j) := fun hy => h.mp hy hy
  exact hn (h.mpr hn)

/-- If earlier matching outputs can be detected, obtain an infinite negative
    sequence without such matches. For isomorphism the transfer hypothesis
    only needs to hold on outputs of F. -/
theorem distinct_negatives
    (correct : ∀ i e x, yes (F i e x) ↔ M.runs i e x)
    (safe : ∀ z, yes z → ¬bad z)
    (violations : M.CE fun e x => bad (F e e x))
    (related : O → O → Prop)
    (transfer : ∀ i x j, related (F i i x) (F i i j) → yes (F i i x) → yes (F i i j))
    (earlier : M.CE fun e x => ∃ j, j < x ∧ related (F e e x) (F e e j)) :
    ∃ i, ∀ x, ¬yes (F i i x) ∧ ¬bad (F i i x) ∧
      ∀ j, j < x → ¬related (F i i x) (F i i j) := by
  obtain ⟨i, hi⟩ := avoid correct safe violations earlier
  have neg : ∀ x, ¬yes (F i i x) := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro h
      obtain ⟨j, hj, hm⟩ := (hi x).1.mp h
      exact ih j hj (transfer i x j hm h)
  exact ⟨i, fun x => ⟨neg x, (hi x).2, fun j hj hm =>
    neg x ((hi x).1.mpr ⟨j, hj, hm⟩)⟩⟩

#print axioms avoid
#print axioms hard_negatives
#print axioms distinct_negatives

end Note142
