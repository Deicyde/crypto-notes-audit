import Transport
import Codes

/- Keep the local P_holds equivalence from the pinned proof of
exists_falseClauseProblem, Provable.lean lines 79–107. -/
namespace DepthHierarchy.Arithmetic
open Shared FirstOrder Provable

/-- Retain both definitions under every interpretation of the arithmetic language
given by the source's Numbers class, before specializing to ordinary naturals. -/
structure Realization (d : ℕ) (P : Formula 2) (unsat : Formula 1) : Prop where
  problem : FalseClauseProblem d P unsat
  overNat : ∀ α a x, Holds α P ![a,x] ↔ FalseClause (etaFamily d) α a x
  overModel : ∀ (M : Type) [Numbers M] (α : M → Prop) (a x : M),
    Sat α P ![a,x] ↔ FalseClause (etaFamily d) α a x
  formulaSpec : ∀ (M : Type) [Numbers M] (α : M → Prop) (a : M),
    Sat α unsat ![a] ↔ ∃ x ≤ clauseBound (etaFamily d) a, FalseClause (etaFamily d) α a x

theorem precise_problem (d : ℕ) : ∃ P unsat, Realization d P unsat := by
  let η := etaFamily d
  obtain ⟨P, hP, P_says⟩ := falseClause_definable η (n := 2) 0 1
  obtain ⟨φ, hφ, φ_says⟩ : Definable (n := 1) 1 true fun _ _ α v => ∃ x ≤ clauseBound η (v 0), FalseClause η α (v 0) x := by
    apply Definable.exists_le
    · unfold clauseBound
      definable
    · exact falseClause_definable η _ _
  have P_holds (α a x) : Holds α P ![a, x] ↔ FalseClause η α a x := holds_iff_sat.trans (P_says ℕ α _)
  refine ⟨P, φ, ⟨⟨hP, ?_, hφ, ?_, ?_, ?_⟩, P_holds,
    fun M _ α a x => P_says M α ![a,x], fun M _ α a => φ_says M α ![a]⟩⟩
  · have poly : PolyBounded η.bound := polyBounded_eta d
    have : PolyBounded fun a => clauseBound η a := by simp only [clauseBound, tuple, pair]; fun_prop
    obtain ⟨c, small⟩ := polyBounded_iff_le_pow.1 this
    refine ⟨c + 3, fun a x => ⟨fun α h => ?_, ?_⟩⟩
    · exact Nat.le_trans ((P_holds α a x).1 h).le_bound
        ((small a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact ((falseClause_tree η a x).mono (by omega)).congr fun α => propext (P_holds _ a x)
  · refine proves_of_sat fun M _ α T v a => ?_
    obtain ⟨x, h⟩ := (refutes_eta d).exists_falseClause T a
    exact (φ_says M α _).2 ⟨x, h.le_bound, h⟩
  · intro i proves
    have weaker : T₂ i ⊨ᵇ ∀' φ ⟹ ∀' ∃' P := proves_of_sat fun M _ α _ v all a none =>
      let ⟨x, _, h⟩ := (φ_says M α _).1 (all a)
      none x ((P_says M α _).2 h)
    exact fun M e v => weaker M e v (proves M e v)
  · intro a pos
    have : NeZero a := ⟨pos⟩
    obtain ⟨R⟩ := reading_eta a d
    exact ⟨R.var, fun x => R.clause fun j => (entries x).getD j 0, fun ξ x h => R.falsifies pos ((P_holds _ a x).1 h)⟩

#print axioms precise_problem
end DepthHierarchy.Arithmetic

namespace ArithCheck173
open Complexity DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
variable {η : Family} {a k : ℕ} {A : ThreeCNF} {P Q : Arithmetic.Formula 2}

def answer (E : Encoding η a A) (c : A.Clause) :=
  tuple [writeRow A E.var c 0,writeRow A E.var c 1,writeRow A E.var c 2]

theorem encodes_answer (E : Encoding η a A) (α : ℕ → Bool) (c : A.Clause)
    (h : A.Falsifies (α ∘ E.var) c) :
    FalseClause η (fun v => α v = true) a (answer E c) := by
  refine .inr (η.some (E.has c) ⟨rfl,?_⟩)
  have neg (j : Fin 3) : ¬ IsTrue (fun v => α v = true) (writeRow A E.var c j) := by
    rw [writeRow,writeLit,isTrue_literal,← Bool.eq_iff_iff]
    exact h j
  exact fun h => h.elim (neg 0) (fun e => e.elim (neg 1) (neg 2))

def toProblem (E : Encoding η a A)
    (overNat : ∀ α x, Holds α P ![a,x] ↔ FalseClause η α a x)
    (R : SearchReduction A Q k) : Reduction P a Q k where
  input α := R.input.eval (α ∘ E.var)
  oracle v α := (R.oracle v).eval (α ∘ E.var)
  solution y α := answer E ((R.solution y).eval (α ∘ E.var))
  input_short α := R.input_short _
  input_shallow := ⟨relabel E.var id R.input, by rw [relabel_depth]; exact R.input_shallow,
    funext fun α => relabel_eval _ _ _ α⟩
  oracle_shallow v := ⟨relabel E.var id (R.oracle v), by rw [relabel_depth]; exact R.oracle_shallow v,
    funext fun α => relabel_eval _ _ _ α⟩
  solution_shallow y := ⟨relabel E.var (answer E) (R.solution y),
    by rw [relabel_depth]; exact R.solution_shallow y,funext fun α => relabel_eval _ _ _ α⟩
  correct α y h := (overNat _ _).mpr (encodes_answer E _ _ (R.correct (α ∘ E.var) y h))

#print axioms encodes_answer
#print axioms toProblem
end ArithCheck173
