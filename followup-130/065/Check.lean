import Std

namespace Audit65

theorem decision (n bound r0 r1 : Nat) (h : 2*bound < n)
    (h0 : r0 ≤ bound) (h1 : n ≤ r1 + bound) :
    2*r0 < n ∧ n < 2*r1 := by omega

theorem seven : 2 * 3 < 7 ∧ 7 < 2 * 4 ∧ ¬ (3 < 7 / 2) := by decide

end Audit65

#print axioms Audit65.decision
#print axioms Audit65.seven
