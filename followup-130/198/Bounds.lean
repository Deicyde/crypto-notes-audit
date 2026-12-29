import Std

/- Standalone arithmetic for Theorem 1.2 and the dimension condition of
Corollary 9.9. The inequalities certify the logs without evaluating reals. -/
namespace Audit198

abbrev q : Nat := 1344
abbrev k : Nat := 2 ^ q
abbrev chi : Nat := 6 * q
abbrev m (L : Nat) : Nat := 8 * L * chi
abbrev Lmain : Nat := 2 ^ (q / 28 - 16)
abbrev Lpaper : Nat := 2 ^ 31
abbrev Llong : Nat := 2 ^ (q / 40 + 1)

theorem input :
    2 ^ 1000 ≤ k ∧ q ^ 100 ≤ k ∧
    2 ^ 15 < 8 * chi ∧ 8 * chi ≤ 2 ^ 16 ∧
    Lmain = 2 * Lpaper ∧ 8 * chi ≤ Lpaper := by decide +kernel

theorem dimensions :
    10 * (m Lpaper) ^ 28 ≤ k ∧
    (m Lmain) ^ 28 ≤ k ∧
    k - (9 * k / 10) < (m Lmain) ^ 28 ∧
    k < 10 * (m Lmain) ^ 28 ∧
    k < 10 * (m Llong) ^ 28 := by decide +kernel

theorem conclusion :
    k ≤ (2 * m Lpaper) ^ 40 ∧ k ≤ (Lpaper / 2) ^ 60 ∧
    k ≤ (2 * m Lmain) ^ 40 ∧ k ≤ (Lmain / 2) ^ 60 := by decide +kernel
end Audit198

#print axioms Audit198.input
#print axioms Audit198.dimensions
#print axioms Audit198.conclusion
