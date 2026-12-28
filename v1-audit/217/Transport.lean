import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace Transport

variable {ι : Type} [Fintype ι]

theorem pair {u v a b : ℝ} (ha : 0 < a) (cross : 1 ≤ a*b) :
    2*u*v ≤ u^2*a + v^2*b := by
  apply le_of_mul_le_mul_left _ ha
  linarith [sq_nonneg (u*a-v), mul_le_mul_of_nonneg_left cross (sq_nonneg v)]

theorem incoming (a : ι → ι → ℝ) (x : ι → ℝ)
    (pos : ∀ i j, 0 < a i j) (cross : ∀ i j, 1 ≤ a i j * a j i)
    (hx : ∀ i, 0 ≤ x i) (row : ∀ i, x i * (∑ j, a i j) ≤ 1) :
    ∑ i, x i ≤ 1 := by
  have bound : (∑ i, ∑ j, x i ^ 2 * a i j) ≤ ∑ i, x i := by
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (row i) (hx i)]
  have both : (∑ i, ∑ j, 2*x i*x j) ≤ ∑ i, ∑ j, (x i^2*a i j + x j^2*a j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => pair (pos i j) (cross i j)
  have left : (∑ i, ∑ j, 2*x i*x j) = 2*(∑ i, x i)^2 := by
    simp only [← mul_sum, ← sum_mul]
    ring
  rw [left] at both
  simp only [sum_add_distrib] at both
  have swap : (∑ i, ∑ j, x j^2*a j i) = ∑ j, ∑ i, x j^2*a j i := sum_comm
  rw [swap] at both
  by_contra! bad
  linarith [mul_lt_mul_of_pos_left bad (by linarith : 0 < ∑ i, x i)]

theorem tail (n : ℕ) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    ((n:ℝ)+1) * (x^n - x^(n+1)) ≤ 1 - x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih lo
    have h' := mul_nonneg (sub_nonneg.mpr hi)
      (sub_nonneg.mpr (show x^(n+1) ≤ 1 from pow_le_one₀ lo hi))
    simp only [pow_succ] at *
    linarith

theorem concentration (n : ℕ) (x : ι → ℝ)
    (p : (n:ℝ)+1 = 128 * Fintype.card ι)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ 1) (peak : ∃ i, x i = 1) :
    128 * (∑ i, x i ^ n) ≤ 129 * (∑ i, x i ^ (n+1)) := by
  obtain ⟨i,top⟩ := peak
  have one : 1 ≤ ∑ j, x j ^ (n+1) := by
    have h := single_le_sum (f := fun j => x j ^ (n+1))
      (fun j _ => pow_nonneg (lo j) _) (mem_univ i)
    simpa only [top,one_pow] using h
  have b : ∑ j, (128 * (Fintype.card ι : ℝ)) * (x j ^ n - x j ^ (n+1)) ≤ ∑ _j : ι, (1:ℝ) := by
    refine sum_le_sum fun j _ => ?_
    rw [← p]
    exact (tail n (lo j) (hi j)).trans (sub_le_self _ (pow_nonneg (lo j) _))
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at b
  have pos : 0 < (Fintype.card ι : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_left one pos.le]

theorem gain {M : ℝ} (peak : 8 ≤ M^2) (pos : 0 ≤ M) :
    (4/7:ℝ) * M ≤ 2*M-4*(129/128) := by
  by_contra! h
  have u : M < (903/320:ℝ) := by linarith
  linarith [mul_lt_mul_of_pos_right u (show 0 < 903/320+M by linarith)]


theorem outgoing (n : ℕ) (x I : ι → ℝ) {M : ℝ}
    (pow : (n:ℝ)+1 = 128 * Fintype.card ι)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ 1) (peak : ∃ i, x i = 1)
    (large : 8 ≤ M^2) (pos : 0 < M)
    (edge : ∀ i, 2*M*x i-4 ≤ M*x i*I i) :
    (4/7:ℝ) * (∑ i, x i ^ (n+1)) ≤ ∑ i, x i ^ (n+1) * I i := by
  have b : ∑ i, (2*M*x i^(n+1)-4*x i^n) ≤ ∑ i, M*(x i^(n+1)*I i) := by
    refine sum_le_sum fun i _ => ?_
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (edge i) (pow_nonneg (lo i) n)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at b
  have total : 0 ≤ ∑ i, x i ^ (n+1) := sum_nonneg fun i _ => pow_nonneg (lo i) _
  apply le_of_mul_le_mul_left _ pos
  linarith [concentration n x pow lo hi peak, mul_le_mul_of_nonneg_right (gain large pos.le) total]

variable {κ : Type} [Fintype κ]

theorem exceptional (x : ι → κ → ℝ) (μ : ι → ℝ) (ν I : κ → ℝ)
    (hx : ∀ i j, 0 ≤ x i j) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hI : ∀ j, 0 ≤ I j)
    (charge : ∀ i, 4/7 ≤ ∑ j, x i j * I j)
    (capacity : ∀ j, ∑ i, x i j ≤ 1)
    (shift : ∀ i j, 0 < x i j → μ i ≤ 2*ν j) :
    ∑ i, μ i ≤ 7/2 * ∑ j, ν j * I j := by
  have bounds :
      (4/7:ℝ) * ∑ i, μ i ≤ 2 * ∑ j, ν j * I j := by
    calc
      _ ≤ ∑ i, ∑ j, (x i j * I j) * μ i := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (charge i) (hμ i)
      _ = ∑ j, ∑ i, (x i j * I j) * μ i := sum_comm
      _ ≤ ∑ j, ∑ i, x i j * (2 * (ν j * I j)) := by
        refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
        rcases (hx i j).eq_or_lt with eq|pos
        · simp [← eq]
        · linarith [mul_le_mul_of_nonneg_left (shift i j pos) (mul_nonneg (hx i j) (hI j))]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [← sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (mul_nonneg (hν j) (hI j))) (capacity j)
  linarith

#print axioms pair
#print axioms incoming
#print axioms tail
#print axioms concentration
#print axioms gain
#print axioms outgoing
#print axioms exceptional
end Transport

namespace Transport
open Finset
variable {ι : Type} [Fintype ι]

private theorem sum_div (f : ι → ℝ) (c : ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by
  simp only [div_eq_mul_inv, sum_mul]

theorem normalizeCross {a b c d M N : ℝ} (p : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pM : 0 < M) (pN : 0 < N) (cross : a*b ≤ c*d) :
    (a/M)^p * (b/N)^p ≤ (c/M)^p * (d/N)^p := by
  rw [← mul_pow, ← mul_pow, div_mul_div_comm, div_mul_div_comm]
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg ha hb) (mul_pos pM pN).le)
    (div_le_div_of_nonneg_right cross (mul_pos pM pN).le) _

theorem column (Y : ι → ι → ℝ) (D : ι → ℝ)
    (pos : ∀ i j, 0 < Y i j)
    (cross : ∀ i j, Y i i * Y j j ≤ Y i j * Y j i)
    (den : ∀ i, ∑ j, Y i j ≤ D i) :
    (∑ i, Y i i / D i) ≤ 1 := by
  have hD (i) : 0 < D i := lt_of_lt_of_le (pos i i) (le_trans
    (single_le_sum (f := Y i) (fun j _ => (pos i j).le) (mem_univ i)) (den i))
  refine incoming (fun i j => Y i j / Y i i) (fun i => Y i i / D i)
    (fun i j => div_pos (pos i j) (pos i i)) ?_
    (fun i => (div_pos (pos i i) (hD i)).le) ?_
  · intro i j
    rw [div_mul_div_comm, one_le_div (mul_pos (pos i i) (pos j j))]
    exact cross i j
  · intro i
    rw [← sum_div, div_mul_div_comm, div_le_iff₀ (mul_pos (hD i) (pos i i)), one_mul, mul_comm (D i)]
    exact mul_le_mul_of_nonneg_left (den i) (pos i i).le

theorem row (n : ℕ) (x I : ι → ℝ) {M : ℝ}
    (pow : (n:ℝ)+1 = 128 * Fintype.card ι)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ 1) (peak : ∃ i, x i = 1)
    (large : 8 ≤ M^2) (pos : 0 < M)
    (edge : ∀ i, 2*M*x i-4 ≤ M*x i*I i) :
    (4/7:ℝ) ≤ ∑ i, (x i ^ (n+1) / (∑ j, x j ^ (n+1))) * I i := by
  have den : 0 < ∑ j, x j ^ (n+1) := by
    obtain ⟨i,h⟩ := peak
    apply lt_of_lt_of_le _ (single_le_sum (f := fun j => x j ^ (n+1))
      (fun j _ => pow_nonneg (lo j) _) (mem_univ i))
    simp [h]
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact (le_div_iff₀ den).mpr (outgoing n x I pow lo hi peak large pos edge)

#print axioms normalizeCross
#print axioms column
#print axioms row
end Transport
