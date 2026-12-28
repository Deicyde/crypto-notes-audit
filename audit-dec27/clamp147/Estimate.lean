import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Clamped147
open Real

def ratio (n : ℕ) : ℝ := (n : ℝ) / ⌈logb 2 (n : ℝ)⌉₊ ^ 2

def bound (n d : ℕ) : ℝ := (d - 1 : ℝ) / 10 ^ 5 * ratio n ^ (1 / (d - 1) : ℝ)

theorem squares (k : ℕ) : (k+1)^2 ≤ 2*(2^k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 2
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide
    rw [pow_succ (2:ℕ) k]
    nlinarith [show 4 ≤ k^2 by exact Nat.pow_le_pow_left (show 2 ≤ k by omega) 2]

theorem half {n : ℕ} (hn : 3 ≤ n) : 1/2 ≤ ratio n := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have t : 0 < ⌈logb 2 (n : ℝ)⌉₊ :=
    Nat.ceil_pos.2 (logb_pos one_lt_two (Nat.one_lt_cast.2 (by omega)))
  obtain ⟨k,hk⟩ : ∃ k, ⌈logb 2 (n:ℝ)⌉₊ = k+1 := ⟨⌈logb 2 (n:ℝ)⌉₊ - 1, by omega⟩
  have lt := ((Nat.ceil_eq_iff (Nat.succ_ne_zero k)).1 hk).1
  rw [Nat.succ_sub_one, lt_logb_iff_rpow_lt one_lt_two pos, rpow_natCast] at lt
  have small : 2^k < n := by exact_mod_cast lt
  have s : (k+1)^2 ≤ 2*n := (squares k).trans (Nat.mul_le_mul_left 2 small)
  unfold ratio
  rw [hk,le_div_iff₀ (by positivity)]
  have h : ((k+1:ℕ):ℝ)^2 ≤ 2*n := by exact_mod_cast s
  linarith

theorem tangent {r e : ℝ} (hr : 1/2 ≤ r) (he : 0 < e) :
    e-1 < e * r ^ (1/e : ℝ) := by
  have h : -1 < log r := by
    have l := log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    have m := log_le_log (by norm_num : (0:ℝ) < 1/2) hr
    rw [one_div, log_inv] at m
    linarith
  rw [rpow_def_of_pos (by linarith : 0 < r)]
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (log r * (1/e))) he.le
  rw [mul_add,show e * (log r * (1/e)) = log r by field_simp] at a
  linarith

theorem large {n d s : ℕ} (hn : 3 ≤ n) (hd : 100000*s+2 ≤ d) : (s:ℝ) < bound n d := by
  have h : (100000:ℝ)*s+2 ≤ d := by exact_mod_cast hd
  have e : 0 < (d:ℝ)-1 := by linarith [(Nat.cast_nonneg (α := ℝ) s)]
  have b := tangent (half hn) e
  unfold bound
  linarith

theorem three : ratio 3 = 3/4 := by
  have h : ⌈logb 2 (3:ℝ)⌉₊ = 2 := by
    apply (Nat.ceil_eq_iff (by decide : (2:ℕ) ≠ 0)).2
    constructor
    · rw [lt_logb_iff_rpow_lt one_lt_two (by norm_num),rpow_natCast]
      norm_num
    · rw [logb_le_iff_le_rpow one_lt_two (by norm_num),rpow_natCast]
      norm_num
  unfold ratio
  rw [show ((3:ℕ):ℝ) = 3 by norm_num,h]
  norm_num

theorem below {d : ℕ} (hd : 2 ≤ d) (small : d ≤ 200001) : bound 3 d < 2 := by
  have lo : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hi : (d:ℝ) ≤ 200001 := by exact_mod_cast small
  have a := rpow_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
    (show 0 < 1/((d:ℝ)-1) by exact one_div_pos.mpr (by linarith))
  unfold bound
  rw [three]
  have h := mul_lt_mul_of_pos_left a (show (0:ℝ) < d-1 by linarith)
  linarith

#print axioms squares
#print axioms half
#print axioms tangent
#print axioms large
#print axioms three
#print axioms below
end Clamped147
