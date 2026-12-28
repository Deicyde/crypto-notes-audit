import ParityThreshold.Parity

/- A depth budget may exceed the size budget. The paper's expression
   remains valid at their minimum, even in that regime. -/
noncomputable section
namespace Clamped147
open Complexity ParityThreshold Real

theorem guard {n s d : ℕ} (h : InSizeDepth .threshold (parity n) s d) :
    InSizeDepth .threshold (parity n) s (min d s) := by
  rcases le_total d s with le | le
  · rwa [min_eq_left le]
  · rw [min_eq_right le]
    exact h.size.depth

theorem clamped {n s d : ℕ} (h : InSizeDepth .threshold (parity n) s d) (hn : 3 ≤ n) :
    (↑(min d s) - 1 : ℝ) / 10 ^ 5 * (n / ⌈logb 2 n⌉₊ ^ 2 : ℝ) ^ (1 / (↑(min d s) - 1) : ℝ) < s := by
  have g := guard h
  exact size_lower_bound g hn (two_le_depth g (by omega)) (min_le_right _ _)

#print axioms guard
#print axioms clamped
#print axioms ParityThreshold.parity_lower_bound
#print axioms ParityThreshold.counting_is_optimal
#print axioms ParityThreshold.most_inputs_need_fewer_gates
end Clamped147
