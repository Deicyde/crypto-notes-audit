  have first : 1 ≤ fixedTuples t ν := by
    rw [fixedTuples_eq_sum_levels (by omega)]
    exact le_add_of_nonneg_right (sum_nonneg fun k _ =>
      mul_nonneg (Nat.cast_nonneg _) (hν.levelTrace_nonneg k))
  have amount : (fixedTuples t ν - 1)^2 ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  refine (aggregate hν ht hjt (by omega) half).trans (add_le_add ?_ ?_)
  · exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) amount)
  · calc
      _ ≤ exp (-j/9) * (exp (j/9) / (n:ℝ)^4) :=
        mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ zero_le_one) long) (by positivity)
      _ = 1 / (n:ℝ)^4 := by rw [neg_div, exp_neg]; field_simp

/-- Two independently chosen laws, including different ones, suffice. -/
theorem sharp_doubling (h : ReducedThreshold n t) (room : 17*t ≤ 8*n)
    (m₁ : Mixes μ₁ t) (m₂ : Mixes μ₂ t) :
    collisions (afterDoubling n t) (μ₁ * μ₂) ≤ 1 + (afterDoubling n t:ℝ)/t^2 + 1/(n:ℝ)^4 := by
  obtain ⟨μ, hμ, squared⟩ := collisions_mul_le_fixedTuples_sq (afterDoubling n t) μ₁ μ₂
  have mixes : Mixes μ t := by obtain rfl | rfl : μ = μ₁ ∨ μ = μ₂ := (by simpa using hμ) <;> assumption
  exact squared.trans ((positiveDefinite_symmetrize μ).sharp h room mixes.fixedTuples_le)

theorem doubling_theorem : ReducedDoubling := by
  intro n t μ₁ μ₂ h third m₁ m₂
  have t_pos := h.t_pos
  have n_pos := h.n_pos
  have r : (afterDoubling n t:ℝ)/t^2 ≤ 2/t := by
    rw [sq, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ t_pos).mpr (by linarith [h.afterDoubling_le, h.gain_le])) t_pos.le
  have error : 1/(n:ℝ)^4 ≤ 1/(t:ℝ) := by
    have big : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := h.two_le; omega)
    have le : (t:ℝ) ≤ n := by exact_mod_cast h.le
    exact one_div_le_one_div_of_le t_pos (le.trans (le_self_pow₀ big (by decide)))
  linarith [sharp_doubling h (by omega) m₁ m₂, show (3:ℝ)/t = 2/t + 1/t by ring]
