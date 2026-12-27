import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace PairBounds

/-- No even number of ordered pairs has relative error below one when
    the predicted count is in (0,1]. -/
theorem antipodal (t : ℝ) (ht' : t ≤ 1) (n : ℕ) :
    t ≤ |2 * (n : ℝ) - t| := by
  cases n with
  | zero =>
    simpa using (le_abs_self t)
  | succ n =>
    apply le_trans _ (le_abs_self _)
    have := Nat.cast_nonneg (α := ℝ) n
    rw [Nat.cast_succ]
    linarith

/-- The recurrence for the integrated coefficient majorant implies the
    uniform bound used in the two-step variation estimate. -/
theorem integral_bound (I : ℕ → ℝ)
    (h0 : I 0 = 1) (h1 : I 1 = 2/3) (h2 : I 2 = 7/15)
    (recurrence : ∀ p : ℕ, (2*((p : ℝ)+1)+1)*I (p+1) = 1+((p : ℝ)+1)*I p) :
    ∀ p : ℕ, 5 * ((p : ℝ)+1) * I p ≤ 7 := by
  intro p
  induction p with
  | zero =>
    rw [h0,Nat.cast_zero]
    linarith
  | succ p ih =>
    have h := recurrence p
    rw [Nat.cast_succ]
    by_cases low : p < 2
    · have cases : p = 0 ∨ p = 1 := by omega
      rcases cases with rfl | rfl
      · rw [h1,Nat.cast_zero]
        linarith
      · rw [h2,Nat.cast_one]
        linarith
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.le_of_not_gt low)
    have h' : 5*(2*((p : ℝ)+1)+1)*I (p+1) ≤ 12 := by linarith
    apply le_of_mul_le_mul_left _ (show 0 < 2*((p : ℝ)+1)+1 by linarith)
    have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ (p : ℝ)+1+1 by linarith)
    linarith

/-- The normalized slack after scaling pays for the full rounding error. -/
theorem slack (m M : ℝ) (hm : 134 ≤ m) (loss : m + 8 ≤ M) :
    38 * (M - 1) ≤ 5 * m * (M - m) := by
  have h := mul_nonneg (show 0 ≤ 5*m-38 by linarith) (show 0 ≤ M-m-8 by linarith)
  linarith

/-- An observed ordered antipodal count is even. Any adjustment y that is
    relatively close both to this count and to the binomial target t has
    tolerance at least (2-t)/(2+t), in cross-multiplied form. -/
theorem sampled {t y r : ℝ} (ht : 0 < t) (hr : r < 1) (n : ℕ)
    (observed : |y - 2 * (n : ℝ)| ≤ r * (2 * (n : ℝ)))
    (target : |y - t| ≤ r * t) :
    2 - t ≤ r * (2 + t) := by
  obtain ⟨l, u⟩ := abs_le.mp observed
  obtain ⟨b, c⟩ := abs_le.mp target
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero] at l u
    linarith [mul_pos (sub_pos.mpr hr) ht]
  | succ k =>
    rw [Nat.cast_succ] at l
    linarith [mul_nonneg (sub_nonneg.mpr hr.le) (Nat.cast_nonneg (α := ℝ) k)]

/-- If only odd distances remain, the last parity inequality bounds the
    retained mass. Here the unadjusted mass is M/2. -/
theorem odd_only (M r retained : ℝ) (adjust : (1-r)*(M/2) ≤ retained)
    (last : 0 ≤ 1-retained) : M-2 ≤ r*M := by
  linarith

#print axioms sampled
#print axioms odd_only
#print axioms antipodal
#print axioms integral_bound
#print axioms slack

end PairBounds
