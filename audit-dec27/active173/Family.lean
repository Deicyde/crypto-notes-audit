import Guard

/-! The guarded arithmetic family. The definability proof is adapted
from Note 173, Arithmetic/Provable/Uniform.lean (CC0).
The original upper address bound remains valid in every model. -/
namespace Active173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

theorem select_definable (η : Family) {n : ℕ} (a x y z : Fin n) :
    Definable 1 true fun _ _ _ v => Select η (v a) ![v x,v y,v z] := by
  simp only [Select, Used, Family.Some, RootClause, ChainClause, ValueClause, RowClause,
    Split, unitClause, partner, matched, color, value, holds, Chain.table, varChain,
    clauseChain, rows]
  definable

def next (η : Family) : Family where
  Has := Select η
  bound a := η.lift.bound a
  has_definable := select_definable η
  bound_likeTerm a := η.lift.bound_likeTerm a
  le_bound h j := η.lift.le_bound (restrict_lift h) j

def family : ℕ → Family
  | 0 => orderings
  | d+1 => next (family d)

theorem bound_eq (d : ℕ) {M : Type} [Numbers M] (a : M) :
    (family d).bound a = (etaFamily d).bound a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change builtBound ((family d).bound a) a 10 = builtBound ((etaFamily d).bound a) a 10
    rw [ih]

/-- The assertion is uniform in the arithmetic model. The old address
bound and the old clause predicate enter the lift in different ways. -/
theorem subset (d : ℕ) {M : Type} [Numbers M] {a : M} {C : Fin 3 → M}
    (h : (family d).Has a C) : (etaFamily d).Has a C := by
  induction d generalizing C with
  | zero => exact h
  | succ d ih =>
    change Select (family d) a C at h
    change LiftClause (etaFamily d) a C
    obtain root | ⟨y,hy,chain⟩ | old := restrict_lift h
    · exact .inl root
    · rw [bound_eq] at hy
      exact .inr (.inl ⟨y,hy,chain⟩)
    · obtain ⟨D,hD,clause⟩ := old.exists
      exact .inr (.inr ((etaFamily d).some (ih hD) clause))

#print axioms select_definable
#print axioms next
#print axioms family
#print axioms bound_eq
#print axioms subset
end Active173
