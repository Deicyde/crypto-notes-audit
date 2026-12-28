import Arith173

/- Retain a variable chain precisely when a signed occurrence of the
old variable exists. The guard is independent of the assignment. -/
namespace Active173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
variable {M : Type} [Numbers M]

def Used (η : Family) (a y : M) : Prop :=
  η.Some a fun c => ∃ j : Fin 3, half (c j) = y

def Select (η : Family) (a : M) (C : Fin 3 → M) : Prop :=
  RootClause a C ∨ (∃ y ≤ η.bound a, Used η a y ∧ ChainClause a (varChain y) C) ∨
    η.Some a fun c => RowClause a c C ∨ ∃ j, ChainClause a (clauseChain c j) C ∨ ValueClause a c j C

theorem restrict_lift {η : Family} {a : M} {C : Fin 3 → M} (h : Select η a C) :
    LiftClause η a C := by
  rcases h with h | ⟨y,hy,_,h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨y,hy,h⟩)
  · exact .inr (.inr h)

theorem seen {η : Family} {a : M} {C : Fin 3 → M} (hc : η.Has a C) (j : Fin 3) :
    Used η a (half (C j)) :=
  η.some hc ⟨j,rfl⟩

theorem small {η : Family} {a y : M} (h : Used η a y) : y ≤ η.bound a := by
  obtain ⟨C,hC,j,rfl⟩ := h.exists
  exact (half_le _).trans (η.le_bound hC j)

#print axioms restrict_lift
#print axioms seen
#print axioms small
end Active173
