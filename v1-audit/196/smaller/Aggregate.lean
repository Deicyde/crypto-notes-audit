/-- Use the sum of the squares, not a bound on a quotient at each level. -/
theorem aggregate (hν : PositiveDefinite ν) (ht : 1 ≤ t) (hj : 16*j ≤ t)
    (hn : 2*(t+j) ≤ n) (hr : 2*t' ≤ 2*t+j) :
    fixedTuples t' (ν^2) ≤ 1 + (t':ℝ) / t^2 * (fixedTuples t ν - 1)^2 +
      exp (-j/9) * (fixedTuples (t+j) (ν^2) - 1) := by
  have pos : (0:ℝ) < t := by exact_mod_cast ht
  have each (k) (hk : k ∈ Icc 1 n) :
      t'.choose k * levelTrace k (ν^2) ≤
      (t':ℝ)/t^2 * (t.choose k * levelTrace k ν)^2 +
      exp (-j/9) * ((t+j).choose k * levelTrace k (ν^2)) := by
    have after := (hν.pow 2).levelTrace_nonneg k
    obtain low | high := le_total (4*k) t
    · have copies : (t'.choose k : ℝ) ≤ (t':ℝ) / t^2 * t.choose k ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
        exact_mod_cast compare_copies (mem_Icc.1 hk).1 low (show 2*t' ≤ 3*t by omega)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul copies (hν.levelTrace_sq_le k) after (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        ((mul_le_mul_of_nonneg_right (high_level ht hj hr high) after).trans (mul_assoc ..).le)
  have total := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  have sqsum : (∑ k ∈ Icc 1 n, ((t.choose k:ℝ) * levelTrace k ν)^2) ≤
      (∑ k ∈ Icc 1 n, (t.choose k:ℝ) * levelTrace k ν)^2 :=
    sum_sq_le_sq_sum_of_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hν.levelTrace_nonneg k)
  rw [fixedTuples_eq_sum_levels (by omega), fixedTuples_eq_sum_levels (by omega),
      fixedTuples_eq_sum_levels hn, add_sub_cancel_left, add_sub_cancel_left, add_assoc]
  exact add_le_add le_rfl (total.trans (add_le_add (mul_le_mul_of_nonneg_left sqsum (by positivity)) le_rfl))
