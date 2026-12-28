import Majority.Statements.Formulas

/- A diagonal comparison for the counting functions of Note 151. The cutoff in
   CountingBound may depend on q. The uniform variant below moves the length
   quantifier in front of the modulus and even discards the last log₁₆ n moduli. -/

namespace Audit151
open Majority Filter Topology

private theorem room (t : ℕ) (ht : 1 ≤ t) : 2 * t + 3 ≤ 16 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t _ ih => rw [pow_succ]; omega

private theorem gain_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ gain n := by
  unfold gain
  refine Real.one_le_rpow ?_ (by norm_num)
  exact (Real.logb_self_eq_one (b := 2) one_lt_two).symm.le.trans
    (Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn))

variable (upper : ∀ t s : ℕ, 1 ≤ t → s ≤ t →
  L (divisible (16 ^ t) (16 ^ t - s)) ≤ 16 ^ t + 2 * 203 ^ t)

include upper

/-- The same threshold in t works for all the last t+1 moduli simultaneously. -/
theorem eventually_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, s ≤ t →
      (L (divisible (16 ^ t) (16 ^ t - s)) : ℝ) <
        c * ((16 ^ t : ℕ) : ℝ) ^ 2 * gain (16 ^ t) := by
  have decay : Tendsto (fun t : ℕ => (203 / 256 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have small : ∀ᶠ t : ℕ in atTop, (203 / 256 : ℝ) ^ t < c / 3 :=
    decay.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 1, small] with t ht h
  intro s hs
  have base : (16 : ℝ) ^ t ≤ 203 ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  rw [div_pow] at h
  have speed := (div_lt_iff₀ (by positivity : (0 : ℝ) < 256 ^ t)).mp h
  have square : (((16 ^ t : ℕ) : ℝ) ^ 2) = 256 ^ t := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm t 2, pow_mul]
    norm_num
  calc
    (L (divisible (16 ^ t) (16 ^ t - s)) : ℝ) ≤ (16 : ℝ) ^ t + 2 * 203 ^ t := by
      exact_mod_cast upper t s ht hs
    _ < c * ((16 ^ t : ℕ) : ℝ) ^ 2 := by rw [square]; linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (gain_ge_one (by have := room t ht; omega))

/-- The boundary q = n - log₁₆ n is already enough. Both q and its distance
    from n are at least the unbounded index t. -/
theorem drifting_counterexamples {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop,
      let n : ℕ := 16 ^ t
      let q := n - t
      t ≤ q ∧ 3 ≤ q ∧ n - q = t ∧ q = n - Nat.log 16 n ∧
        (L (divisible n q) : ℝ) < c * n ^ 2 * gain n := by
  filter_upwards [eventually_ge_atTop 1, eventually_small upper hc] with t ht h
  have := room t ht
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_, h t le_rfl⟩
  rw [Nat.log_pow (by decide : 1 < 16)]

/-- There is no common positive constant and common eventual cutoff even for
    the restricted range 3 ≤ q ≤ n - log₁₆ n. This does not negate CountingBound. -/
theorem no_uniform_cutoff :
    ¬ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 3 ≤ q → q ≤ n - Nat.log 16 n →
      c * n ^ 2 * gain n ≤ L (divisible n q) := by
  rintro ⟨c, hc, bound⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 bound
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop N).and (drifting_counterexamples upper hc)).exists
  obtain ⟨large, three, _, edge, small⟩ := h
  have len : N ≤ 16 ^ t := ht.trans (large.trans (Nat.sub_le _ _))
  exact small.not_ge (hN _ len _ three edge.le)

#print axioms eventually_small
#print axioms drifting_counterexamples
#print axioms no_uniform_cutoff

end Audit151
