import Exact

/- The *same* definitions of the search relation and the sentence
witness both separations. The lower-bound argument is the one in
Arithmetic.lean, with the witnesses retained. -/
namespace DepthHierarchy.Arithmetic
open Complexity FirstOrder Provable

variable {d : ℕ} {P : Formula 2} {unsat : Formula 1}

theorem Realization.unsat_iff (h : Realization d P unsat)
    {M : Type} [Numbers M] (α : M → Prop) (a : M) (pos : a ≠ 0) :
    Sat α unsat ![a] ↔ ∃ c, (etaFamily d).Has a c ∧ ¬ClauseTrue α c := by
  rw [h.formulaSpec]
  constructor
  · rintro ⟨x,_,hx⟩
    obtain ⟨c,hc,_,bad⟩ := (hx.resolve_left (fun e => pos e.1)).exists
    exact ⟨c,hc,bad⟩
  · rintro ⟨c,hc,bad⟩
    have found : FalseClause (etaFamily d) α a (tuple [c 0,c 1,c 2]) :=
      .inr ((etaFamily d).some hc ⟨rfl,bad⟩)
    exact ⟨_,found.le_bound,found⟩

theorem Realization.total (h : Realization d P unsat) : ProvesTotal (d+2) P :=
  h.problem.total _ h.problem.proves

theorem Realization.lower (h : Realization d P unsat) : ¬ProvesTotal (d+1) P := by
  intro total
  obtain ⟨c,hard⟩ := h.problem.hard h.problem.problem_sigma total
  obtain ⟨m,large⟩ := (show ∀ᶠ m : ℕ in .atTop, (m + 3) ^ c < 2 ^ m by growth).exists
  exact Nat.not_le.2 large (hard (2 ^ m) (m + 1) (.refl P Nat.size_pow.le))

theorem Realization.strict (h : Realization d P unsat) :
    (T₂ (d+2) ⊨ᵇ ∀' unsat) ∧ ¬(T₂ (d+1) ⊨ᵇ ∀' unsat) :=
  ⟨h.problem.proves,fun pf => h.lower (h.problem.total _ pf)⟩

/-- The printed literal encoding has its sign bit set for a negated
variable. The arithmetic code sets the bit for a positive variable. -/
def paperCode (v : ℕ) (b : Bool) : ℕ := 2*v + (!b).toNat

theorem literal_conversion (v : ℕ) (b : Bool) :
    paperCode v b = literal v (!b) ∧ half (paperCode v b) = v ∧
    half (literal v b) = v ∧ (paperCode v b % 2 = 1 ↔ b = false) := by
  cases b <;> simp [paperCode,literal]

theorem paper_falsifies (α : ℕ → Prop) (v : ℕ) (b : Bool) :
    (α (half (paperCode v b)) ↔ paperCode v b % 2 = 1) ↔ ¬IsTrue α (literal v b) := by
  obtain ⟨_,h,_,odd⟩ := literal_conversion v b
  rw [h,odd,isTrue_literal]
  cases b <;> simp

#print axioms Realization.unsat_iff
#print axioms Realization.total
#print axioms Realization.lower
#print axioms Realization.strict
#print axioms literal_conversion
#print axioms paper_falsifies
end DepthHierarchy.Arithmetic
