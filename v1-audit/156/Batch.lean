import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

namespace Batch

/-- Weight of one layer in the binomial distribution tilted to probability 7/12,
with the denominator cleared. -/
def weight (d j : ℕ) := 7^j * 5^(12*d-j) * (12*d).choose j

theorem ratio (d j : ℕ) (h : j < 12*d) :
    weight d (j+1) * (5*(j+1)) = weight d j * (7*(12*d-j)) := by
  unfold weight
  calc
    _ = 7^(j+1) * (5^(12*d-(j+1))*5) * ((12*d).choose (j+1)*(j+1)) := by ring
    _ = (7^j*7) * (5^(12*d-j)) * ((12*d).choose j*(12*d-j)) := by
      rw [Nat.choose_succ_right_eq, ← pow_succ, show 12*d-(j+1)+1 = 12*d-j by omega, pow_succ]
    _ = _ := by ring

theorem up (d j : ℕ) (h : j < 7*d) : weight d j ≤ weight d (j+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5*(j+1) by omega)
  rw [ratio d j (by omega)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem down (d j : ℕ) (h : 7*d ≤ j) (k : j < 12*d) :
    weight d (j+1) ≤ weight d j := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5*(j+1) by omega)
  rw [ratio d j k]
  exact Nat.mul_le_mul_left _ (by omega)

theorem mode (d j : ℕ) (h : j ≤ 12*d) : weight d j ≤ weight d (7*d) := by
  rcases Nat.le_total j (7*d) with hj | hj
  · suffices ∀ k, j ≤ k → k ≤ 7*d → weight d j ≤ weight d k from this _ hj le_rfl
    intro k jk
    induction k, jk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun h' => (ih (by omega)).trans (up d k (by omega))
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (down d k hk (by omega)).trans (ih (by omega))

theorem peak (d : ℕ) :
    12^(12*d) ≤ (12*d+1) * (7^(7*d) * 5^(5*d) * (12*d).choose (7*d)) := by
  have h : 12^(12*d) = ∑ j ∈ range (12*d+1), weight d j := by
    simpa only [weight, Nat.cast_id, show (7:ℕ)+5=12 by decide] using (add_pow (7:ℕ) 5 (12*d))
  rw [h]
  refine le_trans (b := ∑ _j ∈ range (12*d+1), weight d (7*d))
    (sum_le_sum fun j hj => mode d j (by have := mem_range.mp hj; omega)) ?_
  simp only [sum_const, card_range, smul_eq_mul, weight, show 12*d-7*d = 5*d by omega, le_refl]

/-- Use the sharper comparison for the tilted probability, including the
fair-coin denominator in the right-hand side. -/
theorem sharp_lower (d : ℕ) :
    6^(12*d) * 2^(12*d) ≤ (12*d+1) * (7^(7*d) * 5^(5*d) * (12*d).choose (7*d)) := by
  rw [← mul_pow]
  exact peak d

/-- On the upper tail every term is at least as heavily tilted as the first. -/
theorem tilt (d j : ℕ) (lo : 7*d ≤ j) (hi : j ≤ 12*d) :
    7^(7*d) * 5^(5*d) * (12*d).choose j ≤ weight d j := by
  unfold weight
  apply Nat.mul_le_mul_right
  have ex : 5*d = (j-7*d)+(12*d-j) := by omega
  calc
    _ = 7^(7*d) * (5^(j-7*d)*5^(12*d-j)) := by rw [← pow_add, ← ex]
    _ ≤ 7^(7*d) * (7^(j-7*d)*5^(12*d-j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le lo]

theorem upper (d : ℕ) :
    7^(7*d) * 5^(5*d) * (∑ j ∈ range (12*d+1), if 7*d ≤ j then (12*d).choose j else 0)
      ≤ 6^(12*d) * 2^(12*d) := by
  have h : 12^(12*d) = ∑ j ∈ range (12*d+1), weight d j := by
    simpa only [weight, Nat.cast_id, show (7:ℕ)+5=12 by decide] using (add_pow (7:ℕ) 5 (12*d))
  rw [← mul_pow, show (6:ℕ)*2=12 by decide, h, mul_sum]
  refine sum_le_sum fun j hj => ?_
  split
  · exact tilt d j (by assumption) (by have := mem_range.mp hj; omega)
  · rw [mul_zero]; exact Nat.zero_le _

theorem constants :
    7 * (6:ℕ)^144 < 7^84 * 5^60 ∧
    2 * (7:ℕ)^84 * 5^60 < 15 * 6^144 ∧
    2 * (61:ℕ)^72 * 5^12 < 60^72 * 6^12 := by decide

/-- The cutoff includes equality. A shift complementing the parity
takes j hits to m-j hits. -/
theorem threshold (d j : ℕ) (h : j ≤ 12*d) :
    (j + 2*d ≤ 12*d-j ∨ 12*d-j + 2*d ≤ j) ↔ j ≤ 5*d ∨ 7*d ≤ j := by omega

/-- The one-sided and opposite one-sided bounds force strict majority
and strict minority once the sample is certified. -/
theorem strict (T j p : ℝ) (pos : 0 < T)
    (lo : 6*T*p-T < j) (hi : j < 6*T*p+T) :
    (2/3 ≤ p → 3*T < j) ∧ (p ≤ 1/3 → j < 3*T) := by
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- A pointwise Bonferroni estimate, valid even when many masks fail. -/
theorem pointwise (z : ℕ) :
    2*z ≤ 2*(if z=0 then 0 else 1) + z*(z-1) := by
  by_cases h : z = 0
  · simp [h]
  rw [if_neg h]
  by_cases one : z = 1
  · simp [one]
  have t := Nat.sub_add_cancel (by omega : 1 ≤ z)
  have hm := Nat.mul_le_mul_right (z-1) (show 2 ≤ z by omega)
  omega

/-- Union probability b, sum of single probabilities u, sum of ordered
pair probabilities v. Only pairwise independence is needed. -/
theorem union_lower (b u v : ℝ) (nonneg : 0 ≤ u) (small : u ≤ 1)
    (pairs : v ≤ u^2) (bonf : 2*u ≤ 2*b+v) : u/2 ≤ b := by nlinarith

/-- A single shifted-minus-original hit has equally likely +1 and -1.
The exponential moment at 6/5 can be bounded using just that symmetry. -/
theorem moment (a : ℝ) (ha : 2*a ≤ 1) :
    a * (6/5) + a * (5/6) + (1-2*a) ≤ 61/60 := by linarith

/-- All inputs of length n, witnesses and shifts of length at most l,
both tails and a full exhaustive computation on the inconclusive branch. -/
theorem budget (n l : ℕ) :
    2^n * 2^(l+1) * 2^(l+1) * 2 * 2^(2*l+1) = (2:ℕ)^(n+4*l+4) := by
  rw [← pow_add, ← pow_add, ← pow_succ, ← pow_add]
  congr 1
  omega

#print axioms ratio
#print axioms up
#print axioms down
#print axioms mode
#print axioms peak
#print axioms sharp_lower
#print axioms tilt
#print axioms upper
#print axioms constants
#print axioms threshold
#print axioms strict
#print axioms pointwise
#print axioms union_lower
#print axioms moment
#print axioms budget

end Batch
