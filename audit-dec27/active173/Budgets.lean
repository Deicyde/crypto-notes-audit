import Strict
import Identical
import Conclusion

/- Pointwise comparison of both search relations. The input prescribed
in the paper can be kept unchanged. The exceptional case zero is
handled on the two arithmetic relations directly. -/
namespace Active173
open Complexity DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
open ArithCheck173

variable {P P' : Arithmetic.Formula 2} {d : ℕ} {φ φ' : Arithmetic.Formula 1}

theorem Chosen.cost (h : Chosen d P φ) (a : ℕ) (ha : a ≠ 0)
    (Q : Arithmetic.Formula 2) (k : ℕ) :
    Nonempty (Reduction P a Q k) ↔ Nonempty (SearchReduction (trimmedEta d a) Q k) := by
  have : NeZero a := ⟨ha⟩
  obtain ⟨T⟩ := matched_family a d
  exact ⟨fun r => (reductions d a Q k).mp (r.elim (h.problem.searchReduction ha)),
    Nonempty.map (toProblem T.S.E (fun α => h.overNat α a))⟩

theorem Chosen.fixed (h : Chosen d P φ) (a : ℕ) (ha : a ≠ 0)
    (Q : Arithmetic.Formula 2) (k b : ℕ) :
    FixedP P a Q k b ↔ Fixed (trimmedEta d a) Q k b := by
  have : NeZero a := ⟨ha⟩
  obtain ⟨T⟩ := matched_family a d
  obtain ⟨⟨f⟩,_⟩ := both d a
  refine ⟨fun r => Fixed.map f (FixedP.toEta h.problem ha r),?_⟩
  rintro ⟨R,hb⟩
  refine ⟨toProblem T.S.E (fun α => h.overNat α a) R,fun α => ?_⟩
  change R.input.eval (α ∘ T.S.E.var) = b
  rw [hb]
  rfl

theorem fixed_zero (hz : ∀ α, Holds α P ![0,0]) (Q : Arithmetic.Formula 2) (k b : ℕ) :
    FixedP P 0 Q k b ↔ b.size ≤ k := by
  constructor
  · rintro ⟨R,h⟩
    have bound := R.input_short (fun _ => false)
    rwa [h] at bound
  · intro hb
    let r : Reduction P 0 Q k :=
      { input := fun _ => b
        oracle := fun _ _ => false
        solution := fun _ _ => 0
        input_short := fun _ => hb
        input_shallow := .const b
        oracle_shallow := fun _ => .const false
        solution_shallow := fun _ => .const 0
        correct := fun α _ _ => hz (fun v => α v) }
    exact ⟨r,fun _ => rfl⟩

theorem equal_budgets (h : Chosen d P φ) (g : Realization d P' φ')
    (a : ℕ) (Q : Arithmetic.Formula 2) (k : ℕ) :
    (Nonempty (Reduction P a Q k) ↔ Nonempty (Reduction P' a Q k)) ∧
    ∀ b, FixedP P a Q k b ↔ FixedP P' a Q k b := by
  by_cases ha : a = 0
  · subst a
    have p (α) : Holds α P ![0,0] := (h.overNat _ _ _).mpr (.inl ⟨rfl,rfl⟩)
    have p' (α) : Holds α P' ![0,0] := (g.overNat _ _ _).mpr (.inl ⟨rfl,rfl⟩)
    exact ⟨iff_of_true ⟨zero_reduction p Q k⟩ ⟨zero_reduction p' Q k⟩,
      fun b => (fixed_zero p Q k b).trans (fixed_zero p' Q k b).symm⟩
  exact ⟨(h.cost a ha Q k).trans (same g a ha Q k).2.1.symm,
    fun b => (h.fixed a ha Q k b).trans (fixed_equivalence g ha Q k b).2.1.symm⟩

theorem Chosen.hard (h : Chosen d P φ) : Hard P d := by
  obtain ⟨R,ψ,g⟩ := precise_problem d
  intro Q hQ hT
  obtain ⟨ε,n,he,hn,lower⟩ := simultaneous g Q hQ hT
  refine ⟨ε,n,he,hn,fun a k ha => ⟨fun r => ?_,(lower a k ha).2⟩⟩
  exact ((equal_budgets h g a Q k).1.mp ⟨r⟩).elim (lower a k ha).1

#print axioms Chosen.cost
#print axioms Chosen.fixed
#print axioms fixed_zero
#print axioms equal_budgets
#print axioms Chosen.hard
end Active173
