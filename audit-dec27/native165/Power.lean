import Downstream

namespace RamLinearTime.Rounded
open Complexity.WordRAM Filter

/-- Only acceptance matters. Only power-of-two times up to the cube are used. -/
def Powers : Prop :=
  ∀ U : Machine, ∃ (V : Machine) (C K : ℕ), ∀ (x : Input) (t : ℕ),
    x.length ≤ t → t ≤ x.length ^ 3 → (∃ i : ℕ, t = 2 ^ i) →
    (U.Outputs x.entries [1] t ↔ ∃ y ∈ strings (2 ^ V.wordLength x.entries) (certificateLength C t),
      Convinces V (K * certificateLength C t) x t y)

theorem of_speedup (h : Speedup) : Powers := by
  intro U
  obtain ⟨V, C, K, ok⟩ := h U 3
  exact ⟨V, C, K, fun x t lo hi _ => (ok x t lo hi).2⟩

def cap (a n : ℕ) := min (2 * (a + 1) * n ^ 2) (n ^ 3)
def deadline (a n : ℕ) := 2 ^ (cap a n).log2

theorem constructible_deadline (a : ℕ) : Constructible (deadline a) := by
  intro α input T n hn _
  exact Computed.two_pow_log2 (f := fun i => cap a (n i)) (by dsimp only [cap]; const_time)

theorem half (a n : ℕ) : cap a n < 2 * deadline a n := by
  have h : cap a n < 2 ^ ((cap a n).log2 + 1) := Nat.lt_log2_self
  rw [pow_succ, mul_comm] at h
  exact h

theorem lower_deadline (a n : ℕ) : n ≤ deadline a n := by
  by_cases small : n ≤ 1
  · exact small.trans Nat.one_le_two_pow
  have h : 2 * n ≤ cap a n := by
    apply le_min
    · exact Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero n)
    · rw [show n ^ 3 = n ^ 2 * n by ring]
      exact Nat.mul_le_mul_right _ ((show 2 ≤ n by omega).trans (Nat.le_self_pow two_ne_zero n))
  have := half a n
  omega

theorem upper_deadline (a : ℕ) {n : ℕ} (two : 2 ≤ n) :
    deadline a n ≤ 2 * (a + 1) * n ^ 2 ∧ deadline a n ≤ n ^ 3 := by
  apply le_min_iff.mp
  exact Nat.log2_self_le (show cap a n ≠ 0 by unfold cap; positivity)

theorem late {a n : ℕ} (large : 2 * (a + 1) ≤ n) :
    (a + 1) * n ^ 2 ≤ deadline a n := by
  have h := half a n
  have le : 2 * (a + 1) * n ^ 2 ≤ n ^ 3 := by
    rw [show n ^ 3 = n * n ^ 2 by ring]
    exact Nat.mul_le_mul_right _ large
  rw [cap, min_eq_left le, Nat.mul_assoc] at h
  omega
