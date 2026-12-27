import Std

/-!
# A pair of nine-clause 3-CNFs

The first seven clauses are common. Swapping two positive literal occurrences
in the last two clauses changes satisfiability while preserving all signed
literal counts. The definitions of truth below match Shared.ProofSystems.CNF.
This file makes no assertion about proof-search algorithms or running times.
-/

namespace Audit174.Pair

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev Formula := List Clause

def Holds (F : Formula) (x : Nat → Bool) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, x l.1 = l.2

def Satisfiable (F : Formula) : Prop := ∃ x, Holds F x

def triple (a b c : Bool) : Clause := [(0,a), (1,b), (2,c)]

def common : Formula :=
  [triple false false false, triple false false true,
   triple false true false,  triple false true true,
   triple true false false,  triple true false true,
   triple true true false]

def lastTwo (i j : Nat) : Formula :=
  [[(0,true), (1,true), (i,true)], [(j,true), (4,true), (5,true)]]

def U : Formula := common ++ lastTwo 2 3
def S : Formula := common ++ lastTwo 3 2

/-- Only variables 3 and 4 are set to true. -/
def assignment (i : Nat) : Bool := i == 3 || i == 4

theorem witness : Holds S assignment := by
  unfold Holds
  decide

theorem sat : Satisfiable S := ⟨assignment, witness⟩

/-- All eight choices of the first three bits are blocked by clauses of U. -/
theorem unsat : ¬ Satisfiable U := by
  rintro ⟨x, hx⟩
  have mem : triple (!(x 0)) (!(x 1)) (!(x 2)) ∈ U := by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have bad := hx _ mem
  simp [triple] at bad

/-- Distinctness even when clause orderings of the same literals are identified. -/
abbrev Proper (F : Formula) : Prop :=
  F.length = 9 ∧ F.flatten.length = 27 ∧ F.Nodup ∧
  (∀ C ∈ F, C.length = 3 ∧ (C.map Prod.fst).Nodup) ∧
  F.Pairwise (fun A B => ¬ A.Perm B)

theorem proper_U : Proper U := by decide
theorem proper_S : Proper S := by decide

/-- In the flattened list the two swapped literals are adjacent. -/
theorem signed_perm : U.flatten.Perm S.flatten := by
  unfold U S
  rw [List.flatten_append, List.flatten_append]
  apply List.Perm.append_left
  exact .cons (0,true) (.cons (1,true) (.swap (3,true) (2,true) [(4,true), (5,true)]))

theorem histogram (l : Literal) : U.flatten.count l = S.flatten.count l :=
  signed_perm.count_eq l

private theorem cost_eq {a b : List Literal} (h : a.Perm b) (w : Literal → Nat) :
    (a.map w).sum = (b.map w).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap _ _ _ => simp only [List.map_cons, List.sum_cons, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Allow arbitrary costs for signed literals, clause widths and fixed overhead. -/
def bits (w : Literal → Nat) (clause : Nat → Nat) (fixed : Nat) (F : Formula) : Nat :=
  fixed + (F.map (fun C => clause C.length)).sum + (F.flatten.map w).sum

theorem equal_bits (w : Literal → Nat) (clause : Nat → Nat) (fixed : Nat) :
    bits w clause fixed U = bits w clause fixed S := by
  unfold bits
  rw [cost_eq signed_perm w]
  rfl

#print axioms witness
#print axioms sat
#print axioms unsat
#print axioms proper_U
#print axioms proper_S
#print axioms signed_perm
#print axioms histogram
#print axioms equal_bits

end Audit174.Pair
