import Layers

/- The exact valid range of the middle-jump argument, and how to
   find a central jump for any fixed positive fractional deficit. -/
namespace Audit151
open Majority

theorem near_iff {n q : ℕ} (hn : 5 ≤ n) (hq : 3 ≤ q) :
    (∃ k, n ≤ 4 * k ∧ 4 * k ≤ 3 * n ∧ JumpsAt (divisible n q) k) ↔
      4 * (q - 1) ≤ 3 * n := by
  have crit := jump_range_iff (n := n) (r := (n+3)/4) (by omega) hq (by omega) (by omega)
  have eq : (∃ k, n ≤ 4 * k ∧ 4 * k ≤ 3 * n ∧ JumpsAt (divisible n q) k) ↔
      ∃ k, (n+3)/4 ≤ k ∧ k + (n+3)/4 ≤ n ∧ JumpsAt (divisible n q) k := by
    refine exists_congr fun _ => and_congr (by omega) (and_congr (by omega) Iff.rfl)
  rw [eq, crit]
  omega

theorem large_radius {n q j : ℕ} (hj : 4 ≤ j) (hn : j^2 ≤ n) (hq : 3 ≤ q) (fit : q + n / j ≤ n) :
    ∃ k, 1 ≤ k ∧ k < n ∧ n ≤ j * min k (n-k) ∧ n ≤ (min k (n-k))^2 ∧
      JumpsAt (divisible n q) k := by
  have pos : 0 < j := by omega
  have big : j ≤ n / j := (Nat.le_div_iff_mul_le pos).2 (by simpa only [sq] using hn)
  have low : 4 * (n / j) ≤ n := (Nat.mul_le_mul_right _ hj).trans (Nat.mul_div_le n j)
  have bound : n < j * (n / j + 1) := Nat.lt_mul_div_succ n pos
  obtain ⟨k, lowk, highk, jump⟩ := jump_range (n := n) (r := n / j + 1)
    (by omega) hq (by omega) (by omega) fit
  have first := bound.le.trans (Nat.mul_le_mul_left j (show n/j+1 ≤ min k (n-k) by omega))
  exact ⟨k, by omega, by omega, first, first.trans
    (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)), jump⟩

#print axioms near_iff
#print axioms large_radius
end Audit151
