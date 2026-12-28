import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
open Finset
namespace Parity

variable {I : Type} [Fintype I]

/-- Arrays of densities on a class of m equally weighted points. -/
structure ClassData (f : I → ℝ) (m p d : ℝ) : Prop where
  card : (Fintype.card I : ℝ) = m
  total : ∑ i, f i = m*p
  nn : ∀ i, 0 ≤ f i
  near : ∀ i, |f i - p| ≤ d

theorem one_side {x y : I → ℝ} {m p q d : ℝ}
    (X : ClassData x m p d) (Y : ClassData y m q d) :
    |(∑ i, x i*y i) - m*p*q| ≤ m*d*p := by
  have h : (∑ i, x i*y i) - m*p*q = ∑ i, x i*(y i-q) := by
    rw [← X.total, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := fun i => x i*d) ?_) ?_)
  · intro i _
    rw [abs_mul, abs_of_nonneg (X.nn i)]
    exact mul_le_mul_of_nonneg_left (Y.near i) (X.nn i)
  · rw [← sum_mul, X.total]
    exact le_of_eq (by ring)

/-- Apply the density bound on either side, or after centering both. -/
theorem centered {x y : I → ℝ} {m p q d : ℝ}
    (X : ClassData x m p d) (Y : ClassData y m q d) (hd : 0 ≤ d) :
    |(∑ i, x i*y i) - m*p*q| ≤ m*d*min d (min p q) := by
  have hm : 0 ≤ m := X.card ▸ Nat.cast_nonneg _
  rw [mul_min_of_nonneg _ _ (mul_nonneg hm hd), mul_min_of_nonneg _ _ (mul_nonneg hm hd)]
  refine le_min ?_ (le_min (one_side X Y) ?_)
  · have h : (∑ i, (x i-p)*(y i-q)) = (∑ i, x i*y i) - m*p*q := by
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, X.total, Y.total,
        sum_const, card_univ, nsmul_eq_mul, X.card]
      ring
    rw [← h]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := fun _ => d*d) ?_) ?_)
    · intro i _
      rw [abs_mul]
      exact mul_le_mul (X.near i) (Y.near i) (abs_nonneg _) hd
    · rw [sum_const, card_univ, nsmul_eq_mul, X.card, mul_assoc]
  · convert one_side Y X using 1
    simp only [mul_comm, mul_left_comm, mul_assoc]

theorem mass (p q d : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hd : 0 ≤ d) (small : 2*d ≤ 1) :
    (1-d)*(min d (min p q) + min d (min (1-p) (1-q))) ≤ p*q + (1-p)*(1-q) := by
  let a := min p q
  let b := min (1-p) (1-q)
  have hs : a+b ≤ 1 := by
    dsimp [a,b]
    linarith [min_le_left p q, min_le_left (1-p) (1-q)]
  have id : p*q + (1-p)*(1-q) = a+b-2*a*b := by
    dsimp [a,b]
    rcases le_total p q with h|h
    · rw [min_eq_left h, min_eq_right (by linarith : 1-q ≤ 1-p)]
      ring
    · rw [min_eq_right h, min_eq_left (by linarith : 1-p ≤ 1-q)]
      ring
  rw [id]
  have bound : 0 ≤ 1-d := by linarith
  rcases le_total (a+b) (2*d) with h|h
  · refine (mul_le_mul_of_nonneg_left (add_le_add (min_le_right d a) (min_le_right d b)) bound).trans ?_
    have pos : 0 ≤ a+b := add_nonneg (le_min hp hq) (le_min (by linarith) (by linarith))
    nlinarith [sq_nonneg (a-b), mul_nonneg pos (sub_nonneg.mpr h)]
  · refine (mul_le_mul_of_nonneg_left (add_le_add (min_le_left d a) (min_le_left d b)) bound).trans ?_
    nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-2*d-(a+b) by linarith)]

theorem two_classes {J : Type} [Fintype J] {x y : I → ℝ} {u v : J → ℝ}
    {m p q d : ℝ}
    (X : ClassData x m p d) (Y : ClassData y m q d)
    (U : ClassData u m (1-p) d) (V : ClassData v m (1-q) d)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hd : 0 ≤ d) (small : 2*d ≤ 1) :
    (1-d) * |(∑ i, x i*y i) + (∑ j, u j*v j) - m*(p*q+(1-p)*(1-q))| ≤
      m*d*(p*q+(1-p)*(1-q)) := by
  have hm : 0 ≤ m := X.card ▸ Nat.cast_nonneg _
  rw [show (∑ i, x i*y i) + (∑ j, u j*v j) - m*(p*q+(1-p)*(1-q)) =
      ((∑ i, x i*y i) - m*p*q) + ((∑ j, u j*v j) - m*(1-p)*(1-q)) by ring]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (centered X Y hd) (centered U V hd))) (by linarith : 0 ≤ 1-d)) ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mass p q d hp hp1 hq hq1 hd small) (mul_nonneg hm hd)

theorem sharp (d : ℝ) :
    (1-d)*(2*d^2) = d*(d*(1-d)+(1-d)*d) ∧
    2*((1-d)^2+d^2+2*d^2) = 2-4*d+8*d^2 := by constructor <;> ring

/-- The actual coefficient in the main proof pays for 25 disjoint blocks. -/
theorem cost (C r B : ℝ) (hr : 0 ≤ r) (coef : 50*r ≤ C) (big : 1 ≤ B) :
    25*r*↑⌈B⌉₊ ≤ C*B := by
  have u : (↑⌈B⌉₊ : ℝ) ≤ 2*B := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ B)]
  have a := mul_le_mul_of_nonneg_left u hr
  have b := mul_le_mul_of_nonneg_right coef (by linarith : 0 ≤ B)
  linarith

/-- If the two classes are both occupied, this forces every weight to be positive. -/
theorem full (m d p z : ℝ) (hm : 0 < m) (hd : 2*d < 1) (hp : 0 < p)
    (h : (1-d)*|z-m*p| ≤ m*d*p) : 0 < z := by
  by_contra! bad
  have neg := neg_le_abs (z-m*p)
  have hs := mul_le_mul_of_nonneg_left neg (show 0 ≤ 1-d by linarith)
  have hz := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-d by linarith) bad
  have pos := mul_pos (mul_pos hm hp) (show 0 < 1-2*d by linarith)
  linarith

#print axioms one_side
#print axioms centered
#print axioms mass
#print axioms two_classes
#print axioms sharp
#print axioms cost
#print axioms full
end Parity
