/-- Among the low levels, level one has the largest coefficient after squaring. -/
theorem compare_copies {t r k : ℕ} (hk : 1 ≤ k) (low : 4*k ≤ t) (short : 2*r ≤ 3*t) :
    t^2 * r.choose k ≤ r * t.choose k ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp [mul_comm]
  | succ k _ ih =>
    have step : (r-k) * (k+1) ≤ (t-k)^2 := by
      have a : r-k ≤ 2*(t-k) := by omega
      have b : 2*(k+1) ≤ t-k := by omega
      calc
        _ ≤ 2*(t-k)*(k+1) := Nat.mul_le_mul_right _ a
        _ = (t-k)*(2*(k+1)) := by ring
        _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ b
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (k+1)^2 by positivity)
    calc
      t^2 * r.choose (k+1) * (k+1)^2 = t^2 * r.choose k * ((r-k)*(k+1)) := by
        rw [sq (k+1), ← mul_assoc, mul_assoc (t^2), Nat.choose_succ_right_eq]; ring
      _ ≤ r * t.choose k ^ 2 * (t-k)^2 := Nat.mul_le_mul (ih (by omega)) step
      _ = r * t.choose (k+1) ^ 2 * (k+1)^2 := by
        rw [mul_assoc, ← mul_pow, mul_assoc, ← mul_pow, Nat.choose_succ_right_eq]
