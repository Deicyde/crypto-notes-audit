import Cutoff

/- We use the exact JumpBound quantified in the paper's Lean statements.
   No implicit dependence of the constant on the modulus is necessary. -/
namespace Audit151
open Majority Real Filter

theorem compare_gain {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (h : n ≤ r^2) :
    gain n ≤ 2 * gain r := by
  have nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ logb 2 m :=
    logb_nonneg one_lt_two (by exact_mod_cast hm)
  have le := logb_le_logb_of_le (b := (2 : ℝ)) one_lt_two
    (show 0 < (n : ℝ) by exact_mod_cast (show 0 < n by omega))
    (show (n : ℝ) ≤ (r : ℝ)^2 by exact_mod_cast h)
  rw [logb_pow, Nat.cast_ofNat] at le
  unfold gain
  refine (rpow_le_rpow (nonneg n hn) le (by norm_num : (0:ℝ) ≤ 2 / 10 ^ 6)).trans ?_
  rw [Real.mul_rpow (by norm_num) (nonneg r hr)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le one_le_two (by norm_num))
    (Real.rpow_nonneg (nonneg r hr) _)

def FractionBound : Prop :=
  ∃ c > (0 : ℝ), ∀ j n q : ℕ, 4 ≤ j → j^2 ≤ n → 3 ≤ q → q + n / j ≤ n →
    (c / (2 * j)) * n ^ 2 * gain n ≤ L (divisible n q)

theorem fraction_of_jump (jump : JumpBound) : FractionBound := by
  obtain ⟨c, hc, bound⟩ := jump
  refine ⟨c,hc,fun j n q hj hn hq fit => ?_⟩
  obtain ⟨k, low, high, big, sqr, hit⟩ := large_radius hj hn hq fit
  let r := min k (n-k)
  have upper : (n : ℝ) ≤ j * (r : ℝ) := by exact_mod_cast big
  have pos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ng : 0 ≤ gain n := Real.rpow_nonneg
    (Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))) _
  have up : gain n ≤ 2 * gain r := compare_gain (by omega) (by unfold r; omega) sqr
  have scale := mul_le_mul upper up ng (by positivity : (0:ℝ) ≤ j * (r : ℝ))
  have hh := mul_le_mul_of_nonneg_left scale (by positivity : (0:ℝ) ≤ c * n)
  refine le_trans ?_ (bound n k _ low high hit)
  change _ ≤ c * (n:ℝ) * r * gain r
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * (j:ℝ))).2
  linarith only [hh]

def MiddleBound : Prop :=
  ∃ c > (0 : ℝ), ∀ n k : ℕ, ∀ f : BoolFn (Fin n), n ≤ 4 * k → 4 * k ≤ 3 * n → JumpsAt f k →
    c * n ^ 2 * gain n ≤ L f

def WideCount : Prop :=
  ∃ c > (0 : ℝ), ∀ n q : ℕ, 5 ≤ n → 3 ≤ q → 4 * (q-1) ≤ 3 * n →
    c * n ^ 2 * gain n ≤ L (divisible n q)

theorem wide_of_middle (h : MiddleBound) : WideCount := by
  obtain ⟨c,pos,bound⟩ := h
  refine ⟨c,pos,fun n q hn hq le => ?_⟩
  obtain ⟨k,lo,hi,hit⟩ := (near_iff hn hq).2 le
  exact bound n k _ lo hi hit

theorem fixed_count (h : WideCount) : CountingBound := by
  obtain ⟨c,hc,bound⟩ := h
  refine ⟨c,hc,fun q hq => ?_⟩
  filter_upwards [eventually_ge_atTop (4*q)] with n hn
  exact bound n q (by omega) hq (by omega)

#print axioms compare_gain
#print axioms fraction_of_jump
#print axioms wide_of_middle
#print axioms fixed_count
end Audit151
