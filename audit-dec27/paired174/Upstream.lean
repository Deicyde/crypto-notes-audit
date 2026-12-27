import Padding
import Shared.ProofSystems.CNF

/-! Check against upstream definitions, without loading any Mathlib modules. -/
namespace Audit174.Pair
open ProofSystems

theorem actual_size (F : Formula) :
    CNF.size (V := Nat) F = F.flatten.length := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    unfold CNF.size at *
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,ih]

theorem same_definitions (F : Formula) :
    CNF.Satisfiable (V := Nat) F ↔ Satisfiable F := Iff.rfl

theorem actual_pair (k m : Nat) :
    let A : CNF Nat := pad k S m
    let B : CNF Nat := pad k U m
    A.WidthAtMost 3 ∧ B.WidthAtMost 3 ∧
    A.size = 3*m + 27 ∧ B.size = 3*m + 27 ∧
    A.Satisfiable ∧ ¬ B.Satisfiable ∧ A.flatten.Perm B.flatten := by
  refine ⟨fun C h => by have := ((valid_S k m).1 C h).1; omega,fun C h => by have := ((valid_U k m).1 C h).1; omega,
    ?_,?_,padded_sat k m,padded_unsat k m,(padded_perm k m).symm⟩
  · exact (actual_size _).trans ((pad_counts k m S).2.trans (congrArg (3*m + ·) proper_S.2.1))
  · exact (actual_size _).trans ((pad_counts k m U).2.trans (congrArg (3*m + ·) proper_U.2.1))

#print axioms actual_size
#print axioms same_definitions
#print axioms actual_pair

end Audit174.Pair
