import Std

namespace Audit67

theorem independentRanks (D u v r : Nat) (hu : 84*u < D) (hv : 84*v < D)
    (bound : r ≤ 6*u + 36*v) : 2*r < D := by omega

theorem margin (D u v r : Nat) (hu : 144*u < D) (hv : 144*v < D)
    (bound : r ≤ 6*u + 36*v) : 24*r < 7*D := by omega

end Audit67

#print axioms Audit67.independentRanks
#print axioms Audit67.margin
