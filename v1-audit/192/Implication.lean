import Bridge
namespace WordEquations.Double

/-- The precise polynomial representation used in the upstream Main file. -/
def PolynomialRepresentation : Prop :=
  ∀ {A : Set ℕ}, REPred (· ∈ A) → ∃ (d : ℕ) (f : MvPolynomial (Fin (d + 1)) ℤ),
    ∀ n, n ∈ A ↔ ∃ x : Fin (d + 1) → ℕ, x 0 = n ∧ f.eval (fun i => (x i : ℤ)) = 0

/-- Only the existence and exact projection of binary outputs is needed. -/
def Projection : Prop :=
  ∀ (d : ℕ) (f : MvPolynomial (Fin (d + 1)) ℤ), ∃ I : ConstrainedEquation Bool,
    I.equation.IsRegular ∧ 0 ∈ I.equation.variables ∧
    ∀ x : Fin (d + 1) → ℕ, (∃ σ, I.IsSolution σ ∧ ∀ i : Fin (d + 1), (σ i).length = x i) ↔
      f.eval (fun i => (x i : ℤ)) = 0

theorem from_statement (main : LengthsCanBeTheZerosOfAnyPolynomial) : Projection := by
  obtain ⟨reduce, _, correct⟩ := main Bool
  intro d f
  obtain ⟨reg, occurs, exactSet⟩ := correct _ f
  exact ⟨reduce _ (termsOf f), reg, occurs 0 (by omega), exactSet⟩

theorem all_lengths (poly : PolynomialRepresentation) (proj : Projection) : LengthsCanBeAnyEnumerableSet := by
  intro α _ A ha
  obtain ⟨d, f, param⟩ := poly ha
  obtain ⟨I, reg, occurs, exactSet⟩ := proj d f
  obtain ⟨J, good, firstJ, same⟩ := move α I reg occurs
  refine ⟨J, good, firstJ, same.trans (Set.ext fun n => ?_)⟩
  simp only [param, ← exactSet]
  exact ⟨fun ⟨σ, solves, first⟩ => ⟨fun i => (σ i).length, first, σ, solves, fun _ => rfl⟩,
    fun ⟨_, first, σ, solves, eq⟩ => ⟨σ, solves, (eq 0).trans first⟩⟩

theorem fixed (h : LengthsCanBeAnyEnumerableSet) : OneFixedEquationIsUndecidable := by
  intro α _
  obtain ⟨I, reg, occurs, eq⟩ := h α {n | ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom}
    ((ComputablePred.halting_problem_re 0).comp (.ofNat _))
  exact ⟨I, reg, occurs, fun dec => ComputablePred.halting_problem 0
    (dec.computable_of_manyOneReducible ⟨_, .encode, by simp [eq]⟩)⟩

theorem ordinary (h : OneFixedEquationIsUndecidable) : RegularEquationsAreUndecidable := by
  intro α _ _ dec
  obtain ⟨I, reg, _, no⟩ := h α
  exact no (decides I {J | J.equation.IsRegular} (fun _ => reg) dec)

theorem stronger (h : OneFixedEquationIsUndecidable) : StrictlyRegularEquationsAreUndecidable := by
  intro α _ _ dec
  obtain ⟨I, reg, occ, no⟩ := h α
  have r := decides (twin I).pad {J | J.IsStrictlyRegular}
    (test_regular (strict reg) (first occ)) dec
  rw [exactLengths] at r
  exact no r

theorem consequence (poly : PolynomialRepresentation) (proj : Projection) :
    RegularEquationsAreUndecidable ∧ StrictlyRegularEquationsAreUndecidable := by
  have h := fixed (all_lengths poly proj)
  exact ⟨ordinary h, stronger h⟩

theorem from_main (poly : PolynomialRepresentation) (main : LengthsCanBeTheZerosOfAnyPolynomial) :
    RegularEquationsAreUndecidable ∧ StrictlyRegularEquationsAreUndecidable :=
  consequence poly (from_statement main)

end WordEquations.Double
