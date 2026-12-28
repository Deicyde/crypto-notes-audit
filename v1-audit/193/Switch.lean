import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace Switch
open Finset

variable {K : Type} [Field K]

/-- The affine form used on the edges of type 1. -/
def plane (A B C D y u v : K) : K := A*v + B*u + C*y + D

/-- The intercept seen on a type 2 edge. -/
def offset (A B D x y u v : K) : K := A*(v-x^2*y) + B*(u-x*y) + D

theorem invariant (A B D x y u v h : K) :
    offset A B D x (y+h) (u+x*h) (v+x^2*h) = offset A B D x y u v := by
  unfold offset
  ring

theorem restrict_line (A B C D x y u v : K) :
    plane A B C D y u v = offset A B D x y u v + (A*x^2+B*x+C)*y := by
  unfold plane offset
  ring

theorem roots (r s x : K) :
    (1:K)*x^2 + (-(r+s))*x + r*s = 0 ↔ x = r ∨ x = s := by
  rw [show (1:K)*x^2 + (-(r+s))*x + r*s = (x-r)*(x-s) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem one_hit (a b y : K) (nz : b ≠ 0) :
    a+b*y = 0 ↔ y = -a/b := by
  rw [eq_div_iff nz, mul_comm y b, eq_neg_iff_add_eq_zero, add_comm]

/-- A nonzero quadratic cannot vanish at three distinct first coordinates. -/
theorem at_most_two (A B C x y z : K) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (rx : A*x^2 + B*x + C = 0) (ry : A*y^2 + B*y + C = 0)
    (rz : A*z^2 + B*z + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have pair (u : K) (ne : x ≠ u) (r : A*u^2+B*u+C=0) : A*(x+u)+B=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ne)
    rw [show (x-u)*(A*(x+u)+B) = (A*x^2+B*x+C)-(A*u^2+B*u+C) by ring, rx, r, sub_self]
  have p := pair y xy ry
  have p' := pair z xz rz
  have h : (y-z)*A = 0 := by
    rw [show (y-z)*A = (A*(x+y)+B)-(A*(x+z)+B) by ring, p, p', sub_self]
  have a := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr yz)
  simp [a] at p
  exact ⟨a,p,by simpa [a,p] using rx⟩

/-- With the correcting second-edge bit, the remaining disagreements
are the other members of the half containing the unique hit. -/
theorem mismatch (marked hit same : Bool) (eq : same = true → marked = hit) :
    ((marked ^^ (!hit)) ^^ same) = true ↔ (marked = hit) ∧ same = false := by
  cases marked <;> cases hit <;> cases same <;> simp_all

theorem same_half {Y : Type} [DecidableEq Y] (s : Finset Y) (marked : Y → Bool)
    (hit : Y) (inside : hit ∈ s) (m : ℕ)
    (balance : ∀ b, #{y ∈ s | marked y = b} = m) :
    #{y ∈ s | ((marked y ^^ (!(marked hit))) ^^ decide (y = hit)) = true} + 1 = m := by
  have eq : {y ∈ s | ((marked y ^^ (!(marked hit))) ^^ decide (y = hit)) = true} =
      (s.filter fun y => marked y = marked hit).erase hit := by
    ext y
    have h : decide (y = hit) = true → marked y = marked hit := by simp; grind
    rw [mem_filter, mismatch _ _ _ h, mem_erase, mem_filter, decide_eq_false_iff_not]
    tauto
  rw [eq, card_erase_add_one (by simp [inside]), balance]

/-- Halves of size m, with r missed roots and s marked roots. -/
theorem count (m r s : ℕ) (hm : 2 ≤ m) (hr : r ≤ m) (hs : s ≤ m) :
    ((m-r) + (m-s)*(m-1) + s*m) + r = m*m+s := by
  have h : (m-s)*(m-1)+(m-s) = (m-s)*m := by
    rw [← Nat.mul_succ, show (m-1).succ = m by omega]
  have h' := congrArg (fun t => t * m) (Nat.sub_add_cancel hs)
  rw [Nat.add_mul] at h'
  omega

theorem numerical :
    let q := (2:ℕ)^16
    let d := q^7 / 8 - q^5
    d = 2^109 - 2^80 ∧ 119*q^7 < 1024*d ∧ 8*d < q^7 ∧ q^7 < 9*d := by decide

#print axioms invariant
#print axioms restrict_line
#print axioms roots
#print axioms one_hit
#print axioms at_most_two
#print axioms mismatch
#print axioms same_half
#print axioms count
#print axioms numerical
/-- Magnitudes of the larger and smaller conditional means on each side.
The classical agreement loses at least the product of both variances. -/
theorem mean_loss (a u b v : ℝ) (au : 0 ≤ u) (ua : u ≤ a) (a1 : a ≤ 1)
    (bv : 0 ≤ v) (vb : v ≤ b) (b1 : b ≤ 1) :
    a*b + a*v + u*b - u*v ≤ 2 - (1-(a^2+u^2)/2)*(1-(b^2+v^2)/2) := by
  have al := au.trans ua
  have bl := bv.trans vb
  have um : u ≤ 1 := ua.trans a1
  have vm : v ≤ 1 := vb.trans b1
  have k : 0 ≤ b+v-u*(b-v) := by nlinarith [mul_nonneg (sub_nonneg.mpr um) (sub_nonneg.mpr vb)]
  have h : a*b + a*v + u*b - u*v ≤ b+v+(a*u)*(b-v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a1) k]
  have g : 0 ≤ 1+a*u-v*(1-a*u) := by
    nlinarith [mul_nonneg al au, mul_nonneg (mul_nonneg al au) bv]
  have r : b+v+(a*u)*(b-v) ≤ 2-(1-a*u)*(1-b*v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr b1) g]
  have l : 0 ≤ 1-(a^2+u^2)/2 := by nlinarith
  have m : 0 ≤ 1-b*v := by nlinarith
  exact (h.trans r).trans (sub_le_sub_left (mul_le_mul (by nlinarith [sq_nonneg (a-u)])
    (by nlinarith [sq_nonneg (b-v)]) (by nlinarith) (by nlinarith [sq_nonneg (a-u)])) _)

/-- For q=65536 the correlation error is at most t/128, where
t is the geometric mean of the two residual variances. -/
theorem comparison (t base actual : ℝ)
    (loss : 4*base ≤ 2-t^2) (error : actual ≤ base+t/128) :
    actual ≤ 1/2+4/65536 := by nlinarith [sq_nonneg (t-1/64:ℝ)]

theorem final_fraction (score : ℝ) (bound : score ≤ 1/2+4/65536) :
    (1:ℝ)/8-1/65536 ≤ (1-score)/4 := by linarith

#print axioms mean_loss
#print axioms comparison
#print axioms final_fraction
end Switch
