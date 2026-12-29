import Std

namespace Audit115

theorem shift (i k : Nat) (hk : k < 3) :
    i % 3 = k ↔ (i + 1) % 3 = (k + 1) % 3 := by omega

theorem disjoint (i j : Nat) (h : i < j) (g : i % 3 = j % 3) : i + 2 < j := by omega

theorem fits (n i : Nat) (h : i < n - 2) : i + 2 < n := by omega

end Audit115

#print axioms Audit115.shift
#print axioms Audit115.disjoint
#print axioms Audit115.fits
