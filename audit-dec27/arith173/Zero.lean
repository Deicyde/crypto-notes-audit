import TrimArith

/- The source selects a special answer at input zero and restricts its
translation to nonzero inputs. The two reduction types really do differ
at this boundary. -/
namespace ArithCheck173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

/-- The arithmetic clause predicate at zero is empty in every model. -/
theorem no_arithmetic_clause {M : Type} [Numbers M] (d : ℕ) (C : Fin 3 → M) :
    ¬ (etaFamily d).Has 0 C := by
  induction d generalizing C with
  | zero =>
    change ¬ OrderingClause 0 C
    rintro ⟨_, h, _⟩
    exact not_lt_of_ge zero_le h
  | succ d ih =>
    change ¬ LiftClause (etaFamily d) 0 C
    rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | other)
    · exact not_lt_of_ge zero_le h
    · exact not_lt_of_ge zero_le h
    · obtain ⟨c, hc, -⟩ := other.exists
      exact ih c hc

theorem answer_zero {M : Type} [Numbers M] (d : ℕ) (α : M → Prop) (x : M) :
    FalseClause (etaFamily d) α 0 x ↔ x = 0 := by
  constructor
  · rintro (⟨_, h⟩ | other)
    · exact h
    · obtain ⟨c, hc, -⟩ := other.exists
      exact (no_arithmetic_clause d c hc).elim
  · exact fun h => .inl ⟨rfl,h⟩

theorem no_native_clause (d : ℕ) : IsEmpty (eta d 0).Clause := by
  induction d with
  | zero =>
    refine ⟨fun c => ?_⟩
    change OP.Clause 0 at c
    cases c with
    | irreflexive x | transitive x _ _ | notMinimal x _ => exact Fin.elim0 x
  | succ d ih =>
    refine ⟨fun c => ?_⟩
    change Lift.Clause (eta d 0) 0 (Lift.rows 0 0) at c
    cases c with
    | root _ w => exact Fin.elim0 w
    | somePartner _ i _ _ _ | onePartner _ i _ _ _ _ _
    | sameColor _ i _ _ _ _ | sameValue _ _ i _ _ _ => exact Fin.elim0 i
    | row c _ => exact ih.false c

theorem no_native_reduction (d : ℕ) (Q : Arithmetic.Formula 2) (k : ℕ) :
    IsEmpty (SearchReduction (eta d 0) Q k) :=
  ⟨fun r => (no_native_clause d).false ((r.solution 0).eval (fun _ => false))⟩

def zero_reduction {P : Arithmetic.Formula 2} (zero : ∀ α, Holds α P ![0, 0])
    (Q : Arithmetic.Formula 2) (k : ℕ) : Reduction P 0 Q k where
  input _ := 0
  oracle _ _ := false
  solution _ _ := 0
  input_short _ := Nat.size_zero.trans_le (Nat.zero_le _)
  input_shallow := .const 0
  oracle_shallow _ := .const false
  solution_shallow _ := .const 0
  correct α _ _ := zero (fun v => α v)

theorem defined_problem (d : ℕ) :
    ∃ P : Arithmetic.Formula 2,
      (∀ α a x, Holds α P ![a, x] ↔ FalseClause (etaFamily d) α a x) ∧
      ∀ Q k, Nonempty (Reduction P 0 Q k) := by
  obtain ⟨P, _, specify⟩ := falseClause_definable (etaFamily d) (n := 2) 0 1
  have h (α a x) : Holds α P ![a, x] ↔ FalseClause (etaFamily d) α a x :=
    holds_iff_sat.trans (specify ℕ α _)
  refine ⟨P, h, fun Q k => ⟨zero_reduction ?_ Q k⟩⟩
  intro α
  exact (h α 0 0).mpr ((answer_zero d α 0).mpr rfl)

theorem all_answers_not_easy {P : Arithmetic.Formula 2} {α : ℕ → Prop}
    (all : ∀ y, Holds α P ![0, y]) : ¬ EasyToCheck P := by
  rintro ⟨c, bound⟩
  exact Nat.not_succ_le_self _ ((bound 0 ((0 + 2)^c + 1)).1 α (all _))

#print axioms no_arithmetic_clause
#print axioms answer_zero
#print axioms no_native_clause
#print axioms no_native_reduction
#print axioms zero_reduction
#print axioms defined_problem
#print axioms all_answers_not_easy
end ArithCheck173
