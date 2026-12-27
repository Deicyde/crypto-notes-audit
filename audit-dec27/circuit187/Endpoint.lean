import AverageThreeSum.Statements
import Cutoff
import WireBudget

/-! The input and output wire budget of note 187, Theorem 1.1.
For the circuit model the endpoint ε = 1 is redundant. Every other
allowed exponent has room for the wires. That latter fact is only a
cost-feasibility result and says nothing about success at 3SUM. -/

noncomputable section
namespace AverageThreeSum.Audit
open Filter

theorem random_wires (n : ℕ) :
    Written.length (randomThreeSum n).Input + Written.length (randomThreeSum n).Output =
      ListWireBudget.wires n := rfl

theorem random_fits_iff (a : ℝ) : Fits randomThreeSum a ↔ 1 < a := by
  change (∀ᶠ n : ℕ in atTop, ListWireBudget.wires n ≤ ⌊(n : ℝ) ^ a⌋₊) ↔ 1 < a
  exact ListWireBudget.iff_superlinear a

theorem random_feasible_iff (a : ℝ) :
    (∃ A : Algorithm randomThreeSum, Cost.AtMost .size A a) ↔ 1 < a :=
  (feasible_iff (R := randomThreeSum) (ϑ := a) (fun _ => none)).trans (random_fits_iff a)

theorem solver_implies_strict {ε : ℝ} {p : ℕ → ℝ}
    (h : HasSolver .size randomThreeSum (2 - ε) p) : ε < 1 := by
  obtain ⟨A,cost,_⟩ := h
  have := (random_feasible_iff (2 - ε)).mp ⟨A,cost⟩
  linarith

theorem endpoint_impossible (p : ℕ → ℝ) :
    ¬ HasSolver .size randomThreeSum (2 - 1) p :=
  fun h => (lt_irrefl (1 : ℝ)) (solver_implies_strict h)

/-- Restrict the upper endpoint only in the circuit case. The time
case is unchanged. The whole statement is equivalent to the original. -/
def OpenCircuitEndpoint : Prop :=
  ∀ (cost : Cost) (ε p : ℝ), 0 < ε → ε ≤ 1 → (cost = .size → ε < 1) →
    0 < p → HasSolver cost randomThreeSum (2 - ε) (fun _ => p) →
    ∀ ε' < ε / 6, ∀ c, Solvable cost (threeSum c) (2 - ε')

theorem main_iff : Main ↔ OpenCircuitEndpoint := by
  constructor
  · intro h cost ε p pos le _ hp solver
    exact h cost ε p pos le hp solver
  · intro h cost ε p pos le hp solver
    refine h cost ε p pos le ?_ hp solver
    intro eq
    subst cost
    exact solver_implies_strict solver

theorem common_for_random {Q : ℕ → Problem} {τ ε x ι : ℝ} (pos : 0 < ι)
    (lt : ε < 1) :
    Reduces .size Q τ randomThreeSum (2 - ε) x ι ↔
    Common Q τ randomThreeSum (2 - ε) x ι := by
  have feasible := (random_feasible_iff (2 - ε)).mpr (by linarith)
  exact ⟨fun h => common_of_reduces h feasible,fun h => reduces_of_common h pos⟩

#print axioms random_wires
#print axioms random_fits_iff
#print axioms random_feasible_iff
#print axioms solver_implies_strict
#print axioms endpoint_impossible
#print axioms main_iff
#print axioms common_for_random

end AverageThreeSum.Audit
