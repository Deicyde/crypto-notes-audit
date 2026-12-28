import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace Votes
open Finset Real

/-- The two parts of the pointwise approximation must be simultaneous. -/
theorem union_budget (s B : ℝ) (hs : 0 < s) (hB : 32 * s ≤ B) : s / B ≤ 1 / 32 := by
  have pos : 0 < B := by linarith
  rw [div_le_div_iff₀ pos (by norm_num : (0:ℝ) < 32)]
  linarith

/-- Parseval before normalization. T indexes both the vote vector and its mask. -/
theorem energy {T : Type} [Fintype T] [DecidableEq T] (w : T → T → ℝ)
    (orth : ∀ x y, ∑ i, w i x * w i y = if x = y then (Fintype.card T : ℝ) else 0)
    (v : T → ℝ) (unit : ∀ x, v x ^ 2 = 1) :
    ∑ i, (∑ x, w i x * v x) ^ 2 = (Fintype.card T : ℝ) ^ 2 := by
  calc
    _ = ∑ i, ∑ x, ∑ y, w i x * w i y * (v x * v y) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sq, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ x, ∑ y, (∑ i, w i x * w i y) * (v x * v y) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
    _ = _ := by
      have unit' (x : T) : v x * v x = 1 := by rw [← sq, unit]
      simp [orth, ite_mul, unit', sq]

/-- An arbitrary Boolean rule on 2m votes has normalized Fourier mass ≤ 2^m. -/
theorem mass {T : Type} [Fintype T] (a : T → ℝ) (B : ℝ) (pos : 0 < B)
    (card : (Fintype.card T : ℝ) = B ^ 2)
    (energy_eq : ∑ i, a i ^ 2 = (Fintype.card T : ℝ) ^ 2) :
    (∑ i, |a i|) / (Fintype.card T : ℝ) ≤ B := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : T => (1 : ℝ)) (fun i => |a i|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs,
    energy_eq, card] at cs
  rw [card, div_le_iff₀ (by positivity)]
  have e : B ^ 2 * (B ^ 2) ^ 2 = (B * B ^ 2) ^ 2 := by ring
  rw [e] at cs
  exact le_of_sq_le_sq cs (by positivity)

/-- Even a tie might give the wrong answer. Count all possible bad patterns. -/
theorem mistakes {T : Type} [Fintype T] (m : ℕ)
    (card : (Fintype.card T : ℝ) = (2 ^ m : ℝ) ^ 2) (bad : T → ℝ)
    (bound : ∀ i, bad i ≤ (1 / 32 : ℝ) ^ m) :
    2 * (∑ i, bad i) ≤ 2 / (2 ^ m : ℝ) ^ 3 := by
  have h := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_const, card_univ, nsmul_eq_mul, card] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm m 2, pow_mul, ← mul_pow, ← pow_mul, Nat.mul_comm m 3, pow_mul]
  rw [show (2:ℝ) ^ 2 * (1/32) = (2 ^ 3)⁻¹ by norm_num, inv_pow, div_eq_mul_inv]

theorem balance (x : ℝ) (lo : 1 ≤ x) (hi : x ≤ 2) : x + 2 / x ^ 3 ≤ 3 := by
  have pos : 0 < x := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have aux : 0 ≤ 2 - x := by linarith
  have h := mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ (2 - x) * x ^ 2 + 2*x + 2 by positivity)
  linarith

/-- A bound on all linear tests of the top gate's arguments and one on the
constant sign suffice for the AND gate. The XOR case needs only one test. -/
theorem apply_gate {F t : ℝ} (pos : 0 < t) (small : t ≤ 1) (nonneg : 0 ≤ F)
    (trivial : F ≤ 1) (bound : ∀ m : ℕ, F ≤ t ^ 4 + 2 * (2 ^ m * t ^ 4 + 2 / (2 ^ m) ^ 3)) :
    F ≤ 4 * t ^ 2 := by
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near ((one_le_div pos).2 small) one_lt_two
  let m := k+1
  have l : 1 ≤ 2 ^ m * t := ((div_lt_iff₀ pos).mp hi).le
  have h : 2 ^ m * t ≤ 2 := by
    dsimp [m]
    rw [pow_succ]
    linarith [(le_div_iff₀ pos).mp lo]
  have fact : 2 ^ m * t ^ 4 + 2 / (2 ^ m) ^ 3 ≤ 3 * t ^ 3 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (balance _ l h) (pow_nonneg pos.le 3))
    field_simp
    <;> ring
  have main : F ≤ 7 * t ^ 3 := by
    linarith [bound m, mul_le_mul_of_nonneg_right small (pow_nonneg pos.le 3)]
  by_contra! bad
  have e1 : F ^ 2 ≤ (7*t^3)^2 := by gcongr
  have e2 : (4*t^2)^3 < F ^ 3 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right trivial (sq_nonneg F), pow_nonneg pos.le 6]

/-- Here z is n divided by the squared degree of a lower-layer parity. -/
theorem circuit_bound {z F : ℝ} (hz : 0 ≤ z) (nonneg : 0 ≤ F) (trivial : F ≤ 1)
    (bound : ∀ m : ℕ, F ≤ exp (-z/8) + 2 * (2 ^ m * exp (-z/8) + 2 / (2 ^ m) ^ 3)) :
    F ≤ 4 * exp (-z/16) := by
  have a : exp (-z/32) ^ 4 = exp (-z/8) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have b : exp (-z/32) ^ 2 = exp (-z/16) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← b]
  refine apply_gate (exp_pos _) (exp_le_one_iff.mpr (by linarith)) nonneg trivial ?_
  rw [a]
  exact bound

#print axioms union_budget
#print axioms energy
#print axioms mass
#print axioms mistakes
#print axioms balance
#print axioms apply_gate
#print axioms circuit_bound
end Votes
