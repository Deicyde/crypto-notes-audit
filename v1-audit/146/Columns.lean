import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

namespace Columns

/-- Round a prefix length down to a multiple of w = ceil(N/q).
This counts exactly the missed columns, including incomplete final bins. -/
theorem quantize (N q w k : ℕ) (hw : 0 < w) (h : q * (w-1) < N) (fits : N ≤ q*w)
    :
    (∀ i < N, i / w < q) ∧
    (∀ i, i / w < k / w ↔ i < w * (k / w)) ∧
    w * (k / w) ≤ k ∧ q * (k - w * (k / w)) < N := by
  have e := Nat.div_add_mod k w
  have m := Nat.mod_lt k hw
  refine ⟨fun i hi => (Nat.div_lt_iff_lt_mul hw).2 (hi.trans_le fits),
    fun i => by rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm w], by omega, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h

/-- There is a width satisfying the preceding hypotheses. -/
theorem width (N q : ℕ) (n : 0 < N) (p : 0 < q) :
    ∃ w : ℕ, 0 < w ∧ q * (w-1) < N ∧ N ≤ q*w := by
  refine ⟨(N-1)/q+1, Nat.succ_pos _, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    have := Nat.div_add_mod (N-1) q
    omega
  · rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod (N-1) q
    have := Nat.mod_lt (N-1) p
    omega

variable {X C : Type} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]

/-- Orthogonality computes the exact squared norm of a sum of columns. -/
theorem energy (H : X → X → ℝ) (T : Finset X)
    (orth : ∀ y z, ∑ x, H x y * H x z = if y = z then (Fintype.card X : ℝ) else 0) :
    ∑ x, (∑ y ∈ T, H x y)^2 = (T.card : ℝ) * Fintype.card X := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  have each (y : X) (hy : y ∈ T) : (∑ x, ∑ z ∈ T, H x z * H x y) = (Fintype.card X : ℝ) := by
    rw [sum_comm]
    simp only [orth, sum_ite_eq', if_pos hy]
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul]

/-- A sign matrix with at most |C| column types has limited agreement. -/
theorem correlation (H : X → X → ℝ) (bucket : X → C) (F : X → C → ℝ)
    (orth : ∀ y z, ∑ x, H x y * H x z = if y = z then (Fintype.card X : ℝ) else 0)
    (sign : ∀ x c, (F x c)^2 = 1) :
    (∑ x, ∑ y, F x (bucket y) * H x y)^2 ≤
      (Fintype.card C : ℝ) * (Fintype.card X : ℝ)^3 := by
  let T (c : C) := univ.filter fun y => bucket y = c
  let D (x : X) (c : C) := ∑ y ∈ T c, H x y
  have cut (x : X) : (∑ y, F x (bucket y) * H x y) = ∑ c, F x c * D x c := by
    rw [← sum_fiberwise univ bucket (fun y => F x (bucket y) * H x y)]
    refine sum_congr rfl fun c _ => ?_
    unfold D T
    rw [mul_sum]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  have area : (∑ c, ((T c).card : ℝ)) = Fintype.card X := by
    have A := sum_fiberwise univ bucket (fun _ => (1 : ℝ))
    simpa [T] using A
  have norm : ∑ x, ∑ c, (D x c)^2 = (Fintype.card X : ℝ)^2 := by
    rw [sum_comm]
    unfold D
    rw [sum_congr rfl (fun c _ => energy H (T c) orth), ← sum_mul, area, sq]
  have cs := sum_mul_sq_le_sq_mul_sq ((univ : Finset X) ×ˢ (univ : Finset C))
    (fun p => F p.1 p.2) (fun p => D p.1 p.2)
  simp only [sum_product, sign, norm, sum_const, card_product, card_univ, Nat.cast_mul, nsmul_eq_mul, mul_one] at cs
  simp only [cut]
  exact cs.trans_eq (by ring)

/-- Convert signed correlation to the cap used before the sign-rank bound. -/
theorem cap (a N m c : ℝ) (pos : 0 < N) (ha : 0 < a)
    (right : a*N^2 ≤ c) (limit : c^2 ≤ m*N^3) : a^2*N ≤ m := by
  apply le_of_mul_le_mul_right _ (show 0 < N^3 by positivity)
  calc
    _ = (a*N^2)^2 := by ring
    _ ≤ c^2 := by nlinarith [mul_nonneg ha.le (sq_nonneg N)]
    _ ≤ m*N^3 := limit

/-- D bounds both 2s and the reciprocal advantage. The preceding
correlation bound supplies 'few' when q bounds the number of bins. -/
theorem length_cap {n q s D : ℕ} (two : 2 ≤ D) (size : 2*s ≤ D) (bins : q ≤ D^2)
    (few : 2^n ≤ D^2*q^s) : n ≤ D*(D+2) := by
  have h : 2^n ≤ 2^(D*(D+2)) := by
    calc
      _ ≤ D^2*q^s := few
      _ ≤ D^2*(D^2)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bins _)
      _ = D^(2+2*s) := by rw [← pow_mul, ← pow_add]
      _ ≤ (2^D)^(2+2*s) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ (2^D)^(D+2) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = _ := by rw [pow_mul]
  by_contra! gt
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) gt).not_ge h

theorem entry_bound {n s D : ℕ} (size : 2*s ≤ D) (two : 2 ≤ D) :
    (2*2^n+s)^(s+1) ≤ 2^((s+1)*(n+D)) := by
  have hb : 2+s ≤ 2^D := by
    have := Nat.lt_two_pow_self (n := D)
    omega
  have hh : 2*2^n+s ≤ 2^(n+D) := by
    calc
      _ ≤ (2+s)*2^n := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ ≤ 2^D*2^n := Nat.mul_le_mul_right _ hb
      _ = _ := by rw [← pow_add, Nat.add_comm D]
  rw [Nat.mul_comm (s+1), pow_mul]
  exact Nat.pow_le_pow_left hh _

theorem budgets {n q s D : ℕ} (two : 2 ≤ D) (size : 2*s ≤ D) (bins : q ≤ D^2)
    (short : n ≤ D*(D+2)) :
    n ≤ D^4 ∧ (s+1)*(n+D) ≤ D^5 ∧ 2*((s-1)*q+2)*D ≤ D^5 := by
  have dd := Nat.mul_le_mul_left D two
  have d2 : D*D ≤ D^4 := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have room : D*(D+2)+D ≤ D^4 := by
    have t := Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left two 2)
    nlinarith
  have cap : (s-1)*q+2 ≤ D^3 := by
    calc
      _ ≤ (s-1)*D^2+2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ bins) _
      _ ≤ ((s-1)+1)*D^2 := by rw [Nat.add_mul, one_mul]; nlinarith
      _ ≤ D*D^2 := Nat.mul_le_mul_right _ (by omega)
      _ = D^3 := by ring
  refine ⟨by omega, ?_, ?_⟩
  · calc
      _ ≤ D*D^4 := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  · calc
      _ ≤ D*D^3*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul two cap)
      _ = _ := by ring

#print axioms quantize
#print axioms width
#print axioms energy
#print axioms correlation
#print axioms cap
#print axioms length_cap
#print axioms entry_bound
#print axioms budgets
end Columns
