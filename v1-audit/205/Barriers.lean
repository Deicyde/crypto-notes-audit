import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- The signed total mass of a normalized decision tree. A node may read a
   different row after each possible answer. The mix constructor permits
   finite random choices at no query cost, including padding choices. -/
namespace Audit205
open Finset

inductive Mass (m r : ℝ) : ℕ → ℝ → Prop
  | leaf : Mass m r 0 1
  | node {d n : ℕ} (w v : Fin n → ℝ)
      (lower : m ≤ ∑ i, w i) (size : ∑ i, |w i| ≤ r)
      (child : ∀ i, Mass m r d (v i)) : Mass m r (d+1) (∑ i, w i * v i)
  | mix {d n : ℕ} (p v : Fin n → ℝ)
      (nonneg : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
      (child : ∀ i, Mass m r d (v i)) : Mass m r d (∑ i, p i * v i)

private theorem scalar (w v L H : ℝ) (bot : 0 ≤ L+H) (lo : L ≤ v) (hi : v ≤ H) :
    w * (L+H) + |w| * (L-H) ≤ 2 * (w * v) ∧ w * v ≤ |w| * H := by
  rcases le_total 0 w with a|a
  · rw [abs_of_nonneg a]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left lo a],
      mul_le_mul_of_nonneg_left hi a⟩
  · rw [abs_of_nonpos a]
    constructor
    · nlinarith [mul_le_mul_of_nonpos_left hi a]
    · nlinarith [mul_le_mul_of_nonpos_left (show -H ≤ v by linarith) a]

theorem bounds {m r : ℝ} (left : -r ≤ m) (right : m ≤ r) {d : ℕ} {z : ℝ}
    (h : Mass m r d z) :
    2 * ((r+m)/2)^d - r^d ≤ z ∧ z ≤ r^d := by
  have hr : 0 ≤ r := by linarith
  have ha : 0 ≤ (r+m)/2 := by linarith
  induction h with
  | leaf => norm_num
  | @mix d n p v hp norm _ ih =>
    constructor
    · calc
        _ = ∑ i, p i * (2 * ((r+m)/2)^d - r^d) := by rw [← sum_mul, norm, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i).1 (hp i)
    · calc
        _ ≤ ∑ i, p i * r^d := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i).2 (hp i)
        _ = _ := by rw [← sum_mul, norm, one_mul]
  | @node d n w v lower size _ ih =>
    let L := 2 * ((r+m)/2)^d - r^d
    let H := r^d
    have nn : 0 ≤ L+H := by unfold L H; linarith [pow_nonneg ha d]
    have np : L-H ≤ 0 := by
      unfold L H
      linarith [pow_le_pow_left₀ ha (show (r+m)/2 ≤ r by linarith) d]
    have sum1 := sum_le_sum (s := univ) fun i _ =>
      (scalar (w i) (v i) L H nn (ih i).1 (ih i).2).1
    have sum2 := sum_le_sum (s := univ) fun i _ =>
      (scalar (w i) (v i) L H nn (ih i).1 (ih i).2).2
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum] at sum1
    rw [← sum_mul] at sum2
    constructor
    · have eq : 2 * (2 * ((r+m)/2)^(d+1) - r^(d+1)) = m*(L+H) + r*(L-H) := by
        unfold L H; rw [pow_succ,pow_succ]; ring
      linarith only [sum1, eq, mul_le_mul_of_nonneg_right lower nn,
        mul_le_mul_of_nonpos_right size np]
    · exact sum2.trans ((mul_le_mul_of_nonneg_right size (pow_nonneg hr d)).trans_eq
        (pow_succ' r d).symm)

end Audit205

namespace Audit205

/-- Apply at a row of minimum signed mass m of W = -Z. The last equality
    sums the equation (1-e) W = T(F,F,F) - (1-e) F + T(W,W,W) there. -/
theorem barrier {m e z : ℝ} (left : -(1/2:ℝ) ≤ m) (right : m ≤ 1/2)
    (tree : Mass m (1/2) 3 z) (row : (1-e)*m = e + z) (high : 1/4 ≤ e) :
    e = 1/4 ∧ m = 1/2 := by
  have a := (bounds left right tree).1
  have b : (1+m)*(e-1/4) + (1/2-m)^2 * (5/2+m)/4 ≤ 0 := by
    linarith only [a,row]
  have pos : 0 < 1+m := by linarith
  have pos' : 0 < 5/2+m := by linarith
  have c := mul_nonneg (show 0 ≤ 1+m by linarith) (sub_nonneg.mpr high)
  have d := mul_nonneg (sq_nonneg (1/2-m)) (show 0 ≤ 5/2+m by linarith)
  constructor
  · by_contra ne
    have e' := mul_pos pos (sub_pos.mpr (lt_of_le_of_ne high (Ne.symm ne)))
    linarith
  · by_contra ne
    have m' := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))) pos'
    linarith

/-- At success 2/3 even a larger ball of radius 37/50 is impossible. -/
theorem two_thirds {m z : ℝ} (left : -(37/50:ℝ) ≤ m) (right : m ≤ 37/50)
    (tree : Mass m (37/50) 3 z) (row : (1-1/3)*m = 1/3 + z) : False := by
  have bound := (bounds left right tree).1
  let t := (37/50+m)/2
  have lo : 0 ≤ t := by unfold t; linarith
  have step := mul_nonneg (sq_nonneg (t-59/125)) (show 0 ≤ t + 2*(59/125) by linarith)
  unfold t at step lo
  linarith only [bound, row, step, lo]

end Audit205
#print axioms Audit205.bounds
#print axioms Audit205.barrier
#print axioms Audit205.two_thirds

namespace Audit205

/-- The optimal cubic inequality, for any radius and any signed mass. -/
theorem curve {m e z r a : ℝ} (left : -r ≤ m) (right : m ≤ r)
    (tree : Mass m r 3 z) (row : (1-e)*m = e + z)
    (scale : 1-e = 3*a^2) (pos : 0 ≤ a) :
    e+(1-e)*r-r^3-4*a^3 ≤ 0 := by
  have sign : 0 ≤ (r+m)/2 + 2*a := by linarith
  have lower := (bounds left right tree).1
  have tangent := mul_nonneg (sq_nonneg ((r+m)/2-a)) sign
  have repl := congrArg (fun t : ℝ => t * (r+m)) scale
  linarith only [repl,lower,tangent,row]

/-- The tree cannot attain a radius strictly below the root on the
    decreasing branch. Smaller radii can be enlarged to a first. -/
theorem below {m e z r a R : ℝ} (left : -r ≤ m) (right : m ≤ r)
    (tree : Mass m r 3 z) (row : (1-e)*m = e + z)
    (scale : 1-e = 3*a^2) (pos : 0 ≤ a) (branch : a ≤ r)
    (root : e+(1-e)*R-R^3-4*a^3 = 0) : R ≤ r := by
  have bound := curve left right tree row scale pos
  by_contra! h
  have p : 0 < R^2+R*r+r^2-3*a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-a by linarith) (show 0 ≤ r+a by linarith),
      mul_nonneg (show 0 ≤ R-r by linarith) (show 0 ≤ r by linarith),
      mul_pos (show 0 < R-r by linarith) (show 0 < R+r by linarith)]
  have gap := mul_pos (sub_pos.mpr h) p
  have repl := congrArg (fun t : ℝ => t * (R-r)) scale
  linarith only [root,bound,gap,repl]

end Audit205

#print axioms Audit205.curve
#print axioms Audit205.below
