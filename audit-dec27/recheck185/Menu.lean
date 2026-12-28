import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-! Correlation with an arbitrary menu of block words.
Rows with a bad repaired coordinate or an invalid character are zeroed. -/

namespace Recheck185
open Finset

variable {X P J Y : Type} [Fintype X] [Fintype P] [Fintype J] [DecidableEq J] [DecidableEq Y]

/-- Flipping one sign in a product by a bijection makes its sum zero. -/
theorem cancel_pair (u v : P → ℤ) (shift : P ≃ P)
    (flip : ∀ p, u (shift p) * v (shift p) = -(u p * v p)) :
    ∑ p, u p * v p = 0 := by
  have h := Equiv.sum_comp shift (fun p => u p * v p)
  simp only [flip, sum_neg_distrib] at h
  omega

def block (u : X → P → ℤ) (pick : X → J) (j : J) (p : P) : ℤ :=
  ∑ x, if pick x = j then u x p else 0

theorem gram (u : X → P → ℤ) (pick : X → J) :
    (∑ j, ∑ p, block u pick j p ^ 2) =
      ∑ x, ∑ y, if pick x = pick y then ∑ p, u x p * u y p else 0 := by
  simp only [block, sq, sum_mul_sum]
  calc
    _ = ∑ x, ∑ y, ∑ j, ∑ p,
        (if pick x = j then u x p else 0) * (if pick y = j then u y p else 0) := by
      simp_rw [← sum_product' (s := (univ : Finset J)) (t := (univ : Finset P)),
        ← sum_product' (s := (univ : Finset X)) (t := (univ : Finset X))]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp [ite_mul, mul_ite, sum_ite_irrel, eq_comm]

/-- The relation between a bound on the size of each repaired fibre
and the squared norm of the sums of the kept signed characters. -/
theorem mass (u : X → P → ℤ) (pick : X → J) (label : X → Y)
    (orth : ∀ x y, label x ≠ label y → ∑ p, u x p * u y p = 0)
    (unit : ∀ x p, u x p = 0 ∨ u x p = -1 ∨ u x p = 1)
    (freq : ∀ x, (2:ℤ)^182 * ∑ y, (if label x = label y then (1 : ℤ) else 0)
      ≤ 18 * Fintype.card X) :
    (2:ℤ)^182 * (∑ j, ∑ p, block u pick j p ^ 2) ≤
      18 * (Fintype.card X : ℤ)^2 * Fintype.card P := by
  rw [gram, mul_sum]
  have row (x : X) : (2:ℤ)^182 *
        (∑ y, if pick x = pick y then ∑ p, u x p * u y p else 0)
        ≤ 18 * Fintype.card X * (Fintype.card P : ℤ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (freq x) (Int.natCast_nonneg (Fintype.card P)))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    by_cases h : label x = label y
    · rw [ite_eq_left h, one_mul]
      split
      · have lim : ∑ p, u x p * u y p ≤ ∑ _ : P, (1 : ℤ) := by
          refine sum_le_sum fun p _ => ?_
          rcases unit x p with h|h|h <;> rcases unit y p with k|k|k <;> rw [h,k] <;> decide
        simpa using lim
      · exact Int.natCast_nonneg _
    · rw [ite_eq_right h, zero_mul, orth x y h, ite_self]
  calc
    _ ≤ ∑ _ : X, (18 : ℤ) * Fintype.card X * Fintype.card P :=
      sum_le_sum fun x _ => row x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The word in a block may be selected after seeing the block.
The chosen word need not be a character or have zero mean. -/
theorem menu (u : X → P → ℤ) (pick : X → J) (label : X → Y) (w : J → P → ℤ)
    (orth : ∀ x y, label x ≠ label y → ∑ p, u x p * u y p = 0)
    (unit : ∀ x p, u x p = 0 ∨ u x p = -1 ∨ u x p = 1)
    (freq : ∀ x, (2:ℤ)^182 * ∑ y, (if label x = label y then (1 : ℤ) else 0)
      ≤ 18 * Fintype.card X)
    (words : ∀ j p, w j p ^ 2 = 1) :
    (2:ℤ)^182 * (∑ x, ∑ p, w (pick x) p * u x p)^2 ≤
      18 * Fintype.card J * ((Fintype.card X : ℤ) * Fintype.card P)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (J × P))
      (fun i => w i.1 i.2) (fun i => block u pick i.1 i.2)
  simp only [Fintype.sum_prod_type, words, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  have regroup : (∑ j, ∑ p, w j p * block u pick j p) =
      ∑ x, ∑ p, w (pick x) p * u x p := by
    simp only [block, mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset X))]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm]
  rw [regroup, Fintype.card_prod, Nat.cast_mul] at cs
  have bound := mass u pick label orth unit freq
  have j := Int.natCast_nonneg (Fintype.card J)
  have p := Int.natCast_nonneg (Fintype.card P)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left cs (by decide)
    _ = ((Fintype.card J : ℤ) * Fintype.card P) * (2^182 *
        ∑ j, ∑ p, block u pick j p ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (mul_nonneg j p)
    _ = _ := by ring

theorem close_to_half (N S loss opposite : ℤ) (pos : 0 < N)
    (kept : (2:ℤ)^182 * S^2 ≤ 18*2^72*N^2)
    (error : 2^64*loss < 20480*N)
    (both : S-loss ≤ N-2*opposite ∧ N-2*opposite ≤ S+loss) :
    (2^49-1)*N < 2^50*opposite ∧ 2^50*opposite < (2^49+1)*N := by
  have lc : -(N) < 2^52*S := by
    by_contra! bad
    have w := mul_nonneg (show 0 ≤ -2^52*S-N by omega) (show 0 ≤ -2^52*S+N by omega)
    nlinarith only [w, kept, mul_pos pos pos]
  have uc : 2^52*S < N := by
    by_contra! bad
    have w := mul_nonneg (show 0 ≤ 2^52*S-N by omega) (show 0 ≤ 2^52*S+N by omega)
    nlinarith only [w, kept, mul_pos pos pos]
  omega

theorem error_budget (D E R B A L : ℤ) (nen : 0 ≤ B) (noise : 0 ≤ A)
    (price : 25*R + 256*B + 5120*A ≤ 51200*E)
    (margin : 2^64*E < D)
    (lost : L ≤ 10*R + B + 8*A) : 2^64*L < 20480*D := by omega

theorem separation (u : X → P → ℤ) (pick : X → J) (label : X → Y) (w : J → P → ℤ)
    (orth : ∀ x y, label x ≠ label y → ∑ p, u x p * u y p = 0)
    (unit : ∀ x p, u x p = 0 ∨ u x p = -1 ∨ u x p = 1)
    (freq : ∀ x, (2:ℤ)^182 * ∑ y, (if label x = label y then (1 : ℤ) else 0)
      ≤ 18 * Fintype.card X)
    (words : ∀ j p, w j p ^ 2 = 1)
    (small : (Fintype.card J : ℤ) ≤ 2^72)
    (N loss opposite : ℤ) (pos : 0 < N)
    (card : N = (Fintype.card X : ℤ) * Fintype.card P)
    (error : 2^64*loss < 20480*N)
    (both : (∑ x, ∑ p, w (pick x) p * u x p) - loss ≤ N-2*opposite ∧
        N-2*opposite ≤ (∑ x, ∑ p, w (pick x) p * u x p) + loss) :
    (2^49-1)*N < 2^50*opposite ∧ 2^50*opposite < (2^49+1)*N := by
  apply close_to_half N _ loss opposite pos _ error both
  rw [card]
  exact (menu u pick label w orth unit freq words).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small (by decide)) (sq_nonneg _))

/-- Common scale D for each branch conditional on a nonzero scalar.
The first two inequalities come from the one-input calculation.
Z is the possible loss outside vanishing. A is eight times the net
excess, allowing the formal field to be larger than q. -/
theorem merge_margin (q D P L Z A : ℤ) (large : 128 ≤ q) (pos : 0 < D)
    (printed : D ≤ q^2 * P)
    (formal : 2*q^3*L ≤ (q+42)*D)
    (loss : q^3*Z ≤ 4*D)
    (net : (q-1)*(P-Z) ≤ q*(A + L)) : D < 4*q^2*A := by
  have hq : 0 < q := by omega
  by_contra! bad
  have a := mul_le_mul_of_nonneg_left printed hq.le
  have b := mul_le_mul_of_nonneg_left net (pow_pos hq 3).le
  have c := mul_le_mul_of_nonneg_left bad (sq_nonneg q)
  have d := mul_pos (mul_pos (show 0 < q-104 by omega) hq) pos
  have z := mul_le_mul_of_nonneg_left loss (show 0 ≤ q-1 by omega)
  have p := mul_le_mul_of_nonneg_left a (show 0 ≤ q-1 by omega)
  have l := mul_le_mul_of_nonneg_left formal hq.le
  nlinarith only [b, c, d, z, p, l, pos]

#print axioms merge_margin
#print axioms cancel_pair
#print axioms gram
#print axioms mass
#print axioms menu
#print axioms close_to_half
#print axioms error_budget
#print axioms separation
end Recheck185
