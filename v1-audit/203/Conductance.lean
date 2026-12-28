import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Conductance

/-- Four blocks of q vertices. The two elementary edge bounds suffice. -/
theorem blocks (s q h e : ℝ) (hs : 0 ≤ s) (hq : q ≤ 4*h)
    (bipartite : 4*e ≤ s^2) (regular : 2*e ≤ q*s) :
    2*e ≤ s^2/4 + 2*h*s := by
  linarith [mul_le_mul_of_nonneg_right hq hs]

/-- Normalized size of the two parts and their mean square. -/
theorem mean_square (x y : ℝ) :
    (x^2+y^2)/2 = ((x+y)/2)^2 + ((x-y)/2)^2 := by ring

theorem boundary_identity (a t : ℝ) :
    2*a - 2*(a*(1-t)) = 2*a*t := by ring

/-- A nonzero eigenvalue with multiplicity at least forty is at most a
fortieth of the trace. This is the trace estimate for the covariance. -/
theorem spectrum {ι : Type} (l : Finset ι) (v : ι → ℝ)
    (pos : ∀ i ∈ l, 0 ≤ v i)
    (mult : ∀ i ∈ l, v i ≠ 0 → ∃ s ⊆ l, 40 ≤ s.card ∧ ∀ j ∈ s, v j = v i) :
    (∑ i ∈ l, v i ^ 2) ≤ (∑ i ∈ l, v i)^2/40 := by
  have term (i : ι) (hi : i ∈ l) : v i^2 ≤ v i * ((∑ j ∈ l, v j)/40) := by
    by_cases zero : v i = 0
    · simp [zero]
    obtain ⟨s, sub, c, eq⟩ := mult i hi zero
    have bound : (40 : ℝ) * v i ≤ ∑ j ∈ l, v j := by
      calc
        _ ≤ (s.card : ℝ) * v i := mul_le_mul_of_nonneg_right (by exact_mod_cast c) (pos _ hi)
        _ = ∑ j ∈ s, v j := by
          rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun j h _ => pos j h)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (pos i hi)
  have h := sum_le_sum term
  rw [← sum_mul] at h
  linarith

/-- Apply the induced edge inequality to all intersections with translates. -/
theorem average {ι : Type} (l : Finset ι) (x y : ι → ℝ) (a e m : ℝ)
    (pos : (0 : ℝ) < l.card)
    (first : ∑ i ∈ l, x i = l.card * m)
    (second : ∑ i ∈ l, y i = l.card * e^2)
    (variance : ∑ i ∈ l, (x i - m)^2 ≤ l.card * ((a-m)^2/40))
    (density : ∀ i ∈ l, y i ≤ x i^2 + (2/3)*x i) :
    e^2 ≤ m^2 + (2/3)*m + (a-m)^2/40 := by
  have term (i : ι) (hi : i ∈ l) :
      y i ≤ (x i-m)^2 + (2*m + 2/3)*x i - m^2 := by linarith [density i hi]
  have h := sum_le_sum term
  rw [second, sum_sub_distrib, sum_add_distrib, ← mul_sum, first, sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem parts (a d t : ℝ) (ha : 0 < a) (ht : t < 1/30)
    (side : -a*t ≤ d ∧ d ≤ a*t) : a^2 + d^2 ≤ 901/900*a^2 := by
  have small : a*t < a/30 := by linarith [mul_lt_mul_of_pos_left ht ha]
  nlinarith [mul_nonneg (show 0 ≤ a/30-d by linarith [side.2])
    (show 0 ≤ a/30+d by linarith [side.1])]

theorem short_products (a m t : ℝ) (ha : 0 < a) (half : a ≤ 1/2)
    (part : m ≤ 901/900*a^2) (short : a-m ≤ 4*a*t) : 1/30 ≤ t := by
  by_contra! h
  linarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left half ha.le]

/-- Either the four-letter calculation or the second moment suffices. -/
theorem conductance (a d t : ℝ) (ha : 0 < a) (half : a ≤ 1/2)
    (cut : -a*t ≤ d ∧ d ≤ a*t) (one_set : 1/3-a ≤ t)
    (proof : let m := a^2 + d^2
             a-m ≤ 4*a*t ∨ (a*(1-t))^2 ≤ m^2 + (2/3)*m + (a-m)^2/40) :
    1/30 ≤ t := by
  by_contra! h
  let m := a^2 + d^2
  have part : m ≤ 901/900*a^2 := parts a d t ha h cut
  rcases proof with short | avg
  · exact (not_lt_of_ge (short_products a m t ha half part short)) h
  have apos : 0 < a^2 := by nlinarith
  have mpos : 0 ≤ m := by unfold m; nlinarith
  have small : m ≤ 901/1800*a := by linarith [mul_le_mul_of_nonneg_left half ha.le]
  have lower : 3/10*a ≤ m := by
    have large : 3/10 ≤ a := by linarith
    unfold m
    linarith [mul_le_mul_of_nonneg_left large ha.le, sq_nonneg d]
  have sm : m^2 ≤ (901/1800*a)^2 :=
    pow_le_pow_left₀ mpos small 2
  have sv : (a-m)^2 ≤ (7/10*a)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have se : (29/30*a)^2 ≤ (a*(1-t))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [mul_lt_mul_of_pos_left h ha]) 2
  change (a*(1-t))^2 ≤ m^2 + (2/3)*m + (a-m)^2/40 at avg
  linarith

/-- The remaining entry of U(x)L(c)U(z) is forced by determinant one. -/
theorem factor {K : Type} [Field K] (a b c d x z : K)
    (det : a * d - b * c = 1) (hc : c ≠ 0)
    (first : a = 1 + x*c) (last : d = 1 + c*z) :
    b = x + (1+x*c)*z := by
  apply mul_right_cancel₀ hc
  calc
    b*c = a*d-1 := by
      rw [sub_eq_iff_eq_add.mp det]; ring
    _ = _ := by rw [first, last]; ring

#print axioms factor
#print axioms blocks
#print axioms mean_square
#print axioms boundary_identity
#print axioms spectrum
#print axioms average
#print axioms parts
#print axioms short_products
#print axioms conductance
end Conductance
