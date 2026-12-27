import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Aggregating the real inner products and binary output biases in Note 168.
The local bound from the quantum measurement and the address regions are
mathematical inputs to this file, as explained in the accompanying note. -/

open Finset
namespace Query168

theorem sum_bound {P : ℕ} (x : Fin P → ℝ) :
    (∑ i, x i)^2 ≤ (P:ℝ) * ∑ i, (x i)^2 := by
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin P)) (fun _ => (1:ℝ)) x

theorem bias_bound {P : ℕ} (hP : 2 ≤ (P:ℝ)) (r d w : Fin P → ℝ)
    (mass : ∑ i, w i ≤ 1)
    (overlap : ∀ i, 1 - 2*w i ≤ r i)
    (unit : ∀ i, (r i)^2 + (d i)^2 ≤ 1) :
    (∑ i, d i)^2 ≤ 4*((P:ℝ)-1) := by
  have pair : (P:ℝ) - 2 * (∑ i, w i) ≤ ∑ i, r i := by
    simpa [sum_sub_distrib, ← Finset.mul_sum] using sum_le_sum
      (s := univ) (fun i _ => overlap i)
  have ball : (∑ i, (r i)^2) + (∑ i, (d i)^2) ≤ (P:ℝ) := by
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => unit i)
  have low : (P:ℝ) - 2 ≤ ∑ i, r i := by linarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (P:ℝ) - 2) low 2
  nlinarith [sum_bound d, sum_bound r, mul_le_mul_of_nonneg_left ball (by linarith : 0 ≤ (P:ℝ))]

theorem bounded_error (P d : ℝ) (h : 35 ≤ P) (b : d^2 ≤ 4*(P-1)) :
    P + d < 2 * P * (2/3) := by
  by_contra! h'
  nlinarith [mul_nonneg (show 0 ≤ P-35 by linarith) (show 0 ≤ P-1 by linarith),
    mul_nonneg (show 0 ≤ 3*d-P by linarith) (show 0 ≤ 3*d+P by linarith)]

theorem exact_error (P d : ℝ) (h : 3 ≤ P) (b : d^2 ≤ 4*(P-1)) :
    P + d < 2 * P := by
  by_contra! h'
  nlinarith [mul_nonneg (show 0 ≤ d-P by linarith) (show 0 ≤ d+P by linarith),
    mul_nonneg (show 0 ≤ P-3 by linarith) (show 0 ≤ P-1 by linarith)]

#print axioms sum_bound
#print axioms bias_bound
#print axioms bounded_error
#print axioms exact_error
end Query168
