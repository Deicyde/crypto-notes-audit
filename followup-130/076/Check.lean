import Std

namespace Audit76

theorem event (length ones agree : Nat) (bit : Bool)
    (good : agree ≤ (if bit then ones else length - ones))
    (valid : ones ≤ length) (wrong : decide (length < 2*ones) ≠ bit) :
    (length + 1) / 2 ≤ length - agree := by
  cases bit <;> simp at good wrong <;> omega

theorem tie : 36^2 = 1296 ∧ (1296+1)/2 = 648 ∧
    4*300 ≤ 1296 ∧ ¬ (1296 < 2*648) := by decide

end Audit76

#print axioms Audit76.event
#print axioms Audit76.tie
