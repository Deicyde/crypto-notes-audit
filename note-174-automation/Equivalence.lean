import LineTime
import DenseCNF.ProofSearch.Converse

/-!
# Three equivalent budgets

The converse used here is note 174's own theorem. All three statements
concern the existence of a deterministic machine and a fixed polynomial.
-/

namespace DenseCNF.Search.LineTime
open Complexity

theorem normalized_characterization : Normalized ↔ P = NP :=
  normalized_iff DenseCNF.automatable_otherwise

theorem original_characterization : DenseCNF.Automatable ↔ P = NP :=
  ⟨DenseCNF.not_automatable,DenseCNF.automatable_otherwise⟩

theorem line_characterization : OnLines ℕ ↔ P = NP :=
  same_automation.symm.trans original_characterization

theorem same_problem : Normalized ↔ DenseCNF.Automatable :=
  normalized_characterization.trans original_characterization.symm

#print axioms normalized_characterization
#print axioms original_characterization
#print axioms line_characterization
#print axioms same_problem
end DenseCNF.Search.LineTime
