import Bound151
import Window

/- Put the source proof and the changing-modulus example on identical
   definitions and in the same minimum-size model. -/
namespace Audit151
open Majority Filter

theorem extended : WideCount := wide_of_middle SymmetricFunctions.jump_near_middle

theorem proportional : FractionBound := fraction_of_jump jump_bound

theorem window : Window := window_of_wide extended

theorem comparison : CountingBound ∧
    ¬∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 3 ≤ q → q ≤ n - Nat.log 16 n →
      c * n ^ 2 * gain n ≤ L (divisible n q) :=
  comparison_of_wide extended

#print axioms Majority.jump_bound
#print axioms Majority.counting_bound
#print axioms Majority.formula_bound
#print axioms extended
#print axioms proportional
#print axioms window
#print axioms comparison
end Audit151
