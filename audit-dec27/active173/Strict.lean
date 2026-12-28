import Answers
import Upper
import Witness

/- Adapt the source definability argument to the guarded family. The
upper bound uses guarded induction. The lower bound can still use
the original decoder, since every retained clause is allowed there. -/
namespace Active173
open Shared Complexity FirstOrder DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

structure Chosen (d : ℕ) (P : Formula 2) (unsat : Formula 1) : Prop where
  problem : FalseClauseProblem d P unsat
  overNat : ∀ α a x, Holds α P ![a,x] ↔ FalseClause (family d) α a x
  overModel : ∀ (M : Type) [Numbers M] (α : M → Prop) (a x : M),
    Sat α P ![a,x] ↔ FalseClause (family d) α a x
  formulaSpec : ∀ (M : Type) [Numbers M] (α : M → Prop) (a : M),
    Sat α unsat ![a] ↔ ∃ x ≤ clauseBound (family d) a, FalseClause (family d) α a x

theorem choose_guarded (d : ℕ) : ∃ P unsat, Chosen d P unsat := by
  let η := family d
  obtain ⟨P, hP, P_says⟩ := falseClause_definable η (n := 2) 0 1
  obtain ⟨φ, hφ, φ_says⟩ : Definable (n := 1) 1 true fun _ _ α v => ∃ x ≤ clauseBound η (v 0), FalseClause η α (v 0) x := by
    apply Definable.exists_le
    · unfold clauseBound
      definable
    · exact falseClause_definable η _ _
  have P_holds (α a x) : Holds α P ![a, x] ↔ FalseClause η α a x := holds_iff_sat.trans (P_says ℕ α _)
  refine ⟨P, φ, ⟨⟨hP, ?_, hφ, ?_, ?_, ?_⟩, P_holds,
    fun M _ α a x => P_says M α ![a,x], fun M _ α a => φ_says M α ![a]⟩⟩
  · have poly : PolyBounded η.bound := by
      have eq : (fun a : ℕ => η.bound a) = (fun a : ℕ => (etaFamily d).bound a) :=
        funext (bound_eq d)
      exact (congrArg PolyBounded eq).mpr (polyBounded_eta d)
    have : PolyBounded fun a => clauseBound η a := by simp only [clauseBound, tuple, pair]; fun_prop
    obtain ⟨c, small⟩ := polyBounded_iff_le_pow.1 this
    refine ⟨c + 3, fun a x => ⟨fun α h => ?_, ?_⟩⟩
    · exact Nat.le_trans ((P_holds α a x).1 h).le_bound
        ((small a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact ((falseClause_tree η a x).mono (by omega)).congr fun α => propext (P_holds _ a x)
  · refine proves_of_sat fun M _ α T v a => ?_
    obtain ⟨x, h⟩ := (refutes d).exists_falseClause T a
    exact (φ_says M α _).2 ⟨x, h.le_bound, h⟩
  · intro i proves
    have weaker : T₂ i ⊨ᵇ ∀' φ ⟹ ∀' ∃' P := proves_of_sat fun M _ α _ v all a none =>
      let ⟨x, _, h⟩ := (φ_says M α _).1 (all a)
      none x ((P_says M α _).2 h)
    exact fun M e v => weaker M e v (proves M e v)
  · intro a pos
    have : NeZero a := ⟨pos⟩
    obtain ⟨R⟩ := reading_eta a d
    exact ⟨R.var, fun x => R.clause fun j => (entries x).getD j 0, fun ξ x h => R.falsifies pos (accept_subset d ((P_holds _ a x).1 h))⟩

#print axioms choose_guarded
variable {d : ℕ} {P : Formula 2} {unsat : Formula 1}

theorem Chosen.unsat_iff (h : Chosen d P unsat)
    {M : Type} [Numbers M] (α : M → Prop) (a : M) (pos : a ≠ 0) :
    Sat α unsat ![a] ↔ ∃ c, (family d).Has a c ∧ ¬ClauseTrue α c := by
  rw [h.formulaSpec]
  constructor
  · rintro ⟨x,_,hx⟩
    obtain ⟨c,hc,_,bad⟩ := (hx.resolve_left (fun e => pos e.1)).exists
    exact ⟨c,hc,bad⟩
  · rintro ⟨c,hc,bad⟩
    have found : FalseClause (family d) α a (tuple [c 0,c 1,c 2]) :=
      .inr ((family d).some hc ⟨rfl,bad⟩)
    exact ⟨_,found.le_bound,found⟩

theorem Chosen.total (h : Chosen d P unsat) : ProvesTotal (d+2) P :=
  h.problem.total _ h.problem.proves

theorem Chosen.lower (h : Chosen d P unsat) : ¬ProvesTotal (d+1) P := by
  intro total
  obtain ⟨c,hard⟩ := h.problem.hard h.problem.problem_sigma total
  obtain ⟨m,large⟩ := (show ∀ᶠ m : ℕ in .atTop, (m + 3) ^ c < 2 ^ m by growth).exists
  exact Nat.not_le.2 large (hard (2 ^ m) (m + 1) (.refl P Nat.size_pow.le))

theorem Chosen.strict (h : Chosen d P unsat) :
    (T₂ (d+2) ⊨ᵇ ∀' unsat) ∧ ¬(T₂ (d+1) ⊨ᵇ ∀' unsat) :=
  ⟨h.problem.proves,fun pf => h.lower (h.problem.total _ pf)⟩

#print axioms Chosen.unsat_iff
#print axioms Chosen.total
#print axioms Chosen.lower
#print axioms Chosen.strict
end Active173
