import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! Anti-concentration of a first hitting time for a finite homogeneous process.
A transition in K consumes one word. The event counted by now consumes none.
Missing mass permits failure or divergence. -/
namespace Clock164
open Finset

structure Wait (Q : Type) [Fintype Q] where
  K : Q → Q → ℝ
  now : Q → ℝ
  step_nn : ∀ x y, 0 ≤ K x y
  now_nn : ∀ x, 0 ≤ now x
  bound : ∀ x, now x + ∑ y, K x y ≤ 1

namespace Wait
variable {Q : Type} [Fintype Q] (p : Wait Q)

def hit (x : Q) : ℕ → ℝ
  | 0 => p.now x
  | t+1 => ∑ y, p.K x y * hit y t

theorem nonneg (x : Q) (t : ℕ) : 0 ≤ p.hit x t := by
  induction t generalizing x with
  | zero => exact p.now_nn x
  | succ t ih => exact sum_nonneg fun y _ => mul_nonneg (p.step_nn x y) (ih y)

theorem total (x : Q) (n : ℕ) : ∑ t ∈ range n, p.hit x t ≤ 1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',add_comm]
    simp only [hit]
    rw [sum_comm]
    refine le_trans (add_le_add le_rfl (sum_le_sum fun y _ => ?_)) (p.bound x)
    rw [← mul_sum]
    exact mul_le_of_le_one_right (p.step_nn x y) (ih y)

/-- Split at a fixed number s of draws, allowing every possible intermediate state. -/
theorem split (x : Q) (t s : ℕ) : p.hit x (t+s) ≤ ∑ y, p.hit y t := by
  induction s generalizing x with
  | zero => exact single_le_sum (fun y _ => p.nonneg y t) (mem_univ x)
  | succ s ih =>
    rw [← Nat.add_assoc,hit]
    refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y) (p.step_nn x y))).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (sum_nonneg fun y _ => p.nonneg y t)
      ((le_add_of_nonneg_left (p.now_nn x)).trans (p.bound x))

/-- A single draw count has probability at most the state count divided by t+1. -/
theorem atom (x : Q) (t : ℕ) : ((t+1 : ℕ) : ℝ) * p.hit x t ≤ Fintype.card Q := by
  calc
    _ = ∑ _i ∈ range (t+1), p.hit x t := by simp
    _ ≤ ∑ i ∈ range (t+1), ∑ y, p.hit y i := by
      refine sum_le_sum fun i hi => ?_
      have eq := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
      exact eq ▸ p.split x i (t-i)
    _ ≤ ∑ _y : Q, (1:ℝ) := by rw [sum_comm];exact sum_le_sum fun y _ => p.total y _
    _ = _ := by simp

/-- The exceptional end of the interval has h−1 possible draw counts. -/
theorem window (x : Q) (D h L : ℕ)
    (short : (h-1)*L ≤ 2*(D-h+1)) :
    (L:ℝ) * ∑ j ∈ range (h-1), p.hit x (D-h+1+j) ≤ 2 * Fintype.card Q := by
  let c : ℝ := ((D-h+1:ℕ):ℝ)
  have hc : 0 < c := by unfold c;positivity
  have bound : c * ∑ j ∈ range (h-1), p.hit x (D-h+1+j) ≤
      ((h-1:ℕ):ℝ) * Fintype.card Q := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ range (h-1), (Fintype.card Q:ℝ) := by
        refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right ?_ (p.nonneg x _)).trans (p.atom x _)
        exact Nat.cast_le.mpr (by omega)
      _ = _ := by simp
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm c,← mul_assoc c]
  refine (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg L)).trans ?_
  rw [← mul_assoc,mul_comm (L:ℝ),mul_comm c 2]
  exact mul_le_mul_of_nonneg_right (by unfold c; exact_mod_cast short) (Nat.cast_nonneg _)

#print axioms nonneg
#print axioms total
#print axioms split
#print axioms atom
#print axioms window
end Wait
end Clock164
