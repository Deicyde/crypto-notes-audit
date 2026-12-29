import Std

namespace Audit108

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem componentBudgets :
    8 * 2^3 = 64 ∧ 8 * (2^3 + 62 * 1^3) > 64 := by decide +kernel

theorem exactRatio :
    63 * fact 62 * 64^64 = 64 * fact 64 * 64^62 ∧
    fact 64 * 64^62 < fact 62 * 64^64 := by decide +kernel

end Audit108

#print axioms Audit108.componentBudgets
#print axioms Audit108.exactRatio
