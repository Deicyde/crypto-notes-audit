theorem log_t_large : 10 ≤ log t := by
  have start : (4096:ℝ) ≤ t := by linarith [h.gain_le, h.log_le_gain, h.one_le_log_t, h.log_le]
  have seven : 7 ≤ log t := by
    rw [le_log_iff_exp_le h.t_pos]
    calc
      exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
      _ ≤ 3 ^ 7 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ t := by linarith
  rw [le_log_iff_exp_le h.t_pos]
  calc
    exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
    _ ≤ (11/4) ^ 10 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ ≤ t := by linarith [h.gain_le, h.log_le_gain, h.log_le]

theorem gain_large : 40960 ≤ gain n t := by linarith [h.log_le_gain, h.log_t_large, h.log_le]

theorem sqrt_le_gain : 200 * √t ≤ gain n t := by
  have eq : t * log t = log n * gain n t := (mul_div_cancel₀ _ h.log_n_pos.ne').symm
  have nonneg : 0 ≤ gain n t := by linarith [h.gain_large]
  refine le_of_pow_le_pow_left₀ two_ne_zero nonneg ?_
  rw [mul_pow, sq_sqrt t.cast_nonneg]
  linarith [mul_le_mul_of_nonneg_right h.log_le_gain nonneg,
    mul_le_mul_of_nonneg_left h.log_t_large t.cast_nonneg, t.cast_nonneg (α := ℝ)]

/-- Use a tangent bound at 16, keeping the entry cost below the square root. -/
theorem entryCost_le : 4 * (n:ℝ)^4 * entryCost n t ≤ exp (gain n t / 153) := by
  have t_pos := h.t_pos
  have n_pos := h.n_pos
  have root_pos : 0 < (t : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have root_sq : (t : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) = √t := by
    rw [← rpow_add t_pos, sqrt_eq_rpow]; norm_num
  have root_large : 11 ≤ (t : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) root_pos.le ?_
    rw [← rpow_mul_natCast (by positivity : (0:ℝ) ≤ t)]
    norm_num
    exact_mod_cast (show (14641:ℝ) ≤ t by linarith [h.gain_large, h.gain_le])
  have log_le_root : 1 + log t ≤ (t : ℝ) ^ (1 / 4 : ℝ) := by
    have tangent := log_le_sub_one_of_pos (div_pos root_pos (by norm_num : (0:ℝ) < 16))
    rw [log_div root_pos.ne' (by norm_num), log_rpow t_pos, show (16:ℝ) = 2^4 by norm_num, log_pow] at tangent
    push_cast at tangent
    linarith [log_two_lt_d9]
  rw [entryCost, ← log_le_iff_le_exp (by positivity)]
  simp (disch := positivity) only [log_mul, log_rpow, log_pow, log_exp, Nat.cast_ofNat]
  have cost := mul_le_mul_of_nonneg_right log_le_root root_pos.le
  rw [root_sq] at cost
  linarith [h.sqrt_le_gain, h.log_le_gain, h.log_t_large, h.log_le,
    show log 4 ≤ 2 by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; push_cast; linarith [log_two_lt_d9]]
