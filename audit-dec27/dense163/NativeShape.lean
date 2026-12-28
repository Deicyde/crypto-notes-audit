import SatTimeSpace.Encodings.DistinctVariables

/-! Which part of the fixed-width to text transformation survives
when a solver is required to work only on densely named formulas? -/

namespace SatTimeSpace.Audit163
open DistinctVariables
open ProofSystems (CNF)

def AllUsed (F : CNF ℕ) : Prop :=
  ∀ i < numVariables F, ∃ C ∈ F, ∃ l ∈ C, l.1 = i

def EqualCounts (F : CNF ℕ) : Prop := numVariables F = F.length

variable {m N : ℕ} {φ : ℕ → Clause}

/-- The gap is present for every source, even one using every variable.
Here N is the offset in the original files, not the audit's new offset. -/
theorem missing_low (hm : 0 < m) (hN : 0 < N) :
    ¬AllUsed (formula N m φ) := by
  intro all
  obtain ⟨C,mem,l,hl,zero⟩ := all 0 (by rw [numVariables_formula hm hN]; omega)
  have every : ∀ C ∈ formula N m φ, ∀ l ∈ C, N ≤ l.1 ∧ l.1 ≤ N + 6*m :=
    (forall_mem_formula (P := fun C => ∀ l ∈ C, N ≤ l.1 ∧ l.1 ≤ N + 6*m)).mpr
      fun _ _ => variables_between hm
  exact (Nat.not_le_of_gt hN) (zero ▸ (every C mem l hl).1)

/-- The published construction has strictly more clauses than
the number declared in the header. -/
theorem different_counts (hm : 0 < m) (lt : 6*m+1 < N) :
    numVariables (formula N m φ) < (formula N m φ).length := by
  rw [length_formula,numVariables_formula hm (by omega)]
  omega

/-- The very first block repeats. -/
theorem same_block :
    block N m m (φ (m % m)) = block N m 0 (φ (0 % m)) := by
  simp [block,copy]

/-- An answer rule at formula level. It carries no time guarantee. -/
def alternate (F : CNF ℕ) : Prop :=
  (AllUsed F ∧ F.Satisfiable) ∨ (¬AllUsed F ∧ ¬F.Satisfiable)

theorem correct_on_dense {F : CNF ℕ} (h : AllUsed F) : alternate F ↔ F.Satisfiable := by
  simp [alternate,h]

theorem opposite_everywhere (hm : 0 < m) (lt : 6*m+1 < N) :
    IsThreeCNF (formula N m φ) ∧ ¬EqualCounts (formula N m φ) ∧
    (alternate (formula N m φ) ↔ ¬(formula N m φ).Satisfiable) := by
  refine ⟨isThreeCNF hm (by omega), (different_counts hm lt).ne, ?_⟩
  simp [alternate,missing_low (φ := φ) hm (show 0 < N by omega)]

#print axioms missing_low
#print axioms different_counts
#print axioms same_block
#print axioms correct_on_dense
#print axioms opposite_everywhere
end SatTimeSpace.Audit163
