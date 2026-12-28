import Asymptotic

namespace Audit151
open Majority Filter Topology

/-- For every sufficiently large length, all moduli in the last logarithmic
    band have subquadratic size, uniformly in their distance from the end. -/
theorem eventually_subquadratic
    (upperAll : ∀ n s : ℕ, 1 ≤ n → s ≤ Nat.log 16 n →
      L (divisible n (n - s)) ≤ n + 2 * 203 ^ (Nat.log 16 n + 1))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → n - Nat.log 16 n ≤ q →
      (L (divisible n q) : ℝ) < c * n ^ 2 := by
  have decay : Tendsto (fun t : ℕ => (203 / 256 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have small : ∀ᶠ t : ℕ in atTop, (203 / 256 : ℝ) ^ t < c / (3 * 203) :=
    decay.eventually (gt_mem_nhds (by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.1 small
  filter_upwards [eventually_ge_atTop (16 ^ T : ℕ)] with n hn
  intro q hq hnear
  let t := Nat.log 16 n
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have start : T ≤ t := Nat.le_log_of_pow_le (by decide : 1 < 16) hn
  have h := hT t start
  rw [div_pow] at h
  have speed := (div_lt_iff₀ (by positivity : (0 : ℝ) < 256 ^ t)).mp h
  have low : (16 : ℝ) ^ t ≤ n := by exact_mod_cast Nat.pow_log_le_self 16 pos.ne'
  have high : (n : ℝ) ≤ 203 ^ (t + 1) := by
    have wide : n ≤ 203 ^ (t + 1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 16) n).le.trans (Nat.pow_le_pow_left (by decide) _)
    exact_mod_cast wide
  have square : (256 : ℝ) ^ t ≤ (n : ℝ) ^ 2 := by
    have eq : ((16 : ℝ) ^ t) ^ 2 = 256 ^ t := by
      rw [← pow_mul, mul_comm t 2, pow_mul]
      norm_num
    rw [← eq]
    exact pow_le_pow_left₀ (by positivity) low _
  have hL := upperAll n (n - q) pos (by omega)
  rw [Nat.sub_sub_self hq] at hL
  calc
    (L (divisible n q) : ℝ) ≤ n + 2 * (203 : ℝ) ^ (t + 1) := by exact_mod_cast hL
    _ ≤ 3 * (203 : ℝ) ^ (t + 1) := by linarith
    _ < c * 256 ^ t := by rw [pow_succ]; linarith
    _ ≤ c * n ^ 2 := mul_le_mul_of_nonneg_left square hc.le

#print axioms eventually_subquadratic
end Audit151
