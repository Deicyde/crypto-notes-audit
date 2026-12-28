import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

namespace Syndrome

/-- One bit flips on every odd bucket. With two bits a fresh uniform
nonzero label cancels any previous nonzero value with probability 1/3. -/
def one (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1-one p i)*p + one p i*(1-p)

noncomputable def two (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1-two p i)*p + two p i*(1-p/3)

theorem one_formula (p : ℝ) (m : ℕ) :
    one p m = (1-(1-2*p)^m)/2 := by
  induction m with
  | zero => simp [one]
  | succ m ih => rw [one,ih,pow_succ]; ring

theorem two_formula (p : ℝ) (m : ℕ) :
    two p m = 3/4*(1-(1-4*p/3)^m) := by
  induction m with
  | zero => simp [two]
  | succ m ih => rw [two,ih,pow_succ]; ring

theorem linear (x : ℝ) (hx : -1 ≤ x) (m : ℕ) :
    1 + m*x ≤ (1+x)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith)
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

/-- The signed bias at the closest required distance increases along each
residue class. Here h is the error count, d the distance parameter. -/
theorem grow (d : ℝ) (h : ℕ) (large : 2 < d) (near : d ≤ 3*h) :
    (1-2/d)^h ≤ (1-2/(d+3))^(h+1) := by
  let x := 6/((d+3)*(d-2))
  have hd : 0 < d := by linarith
  have he : 0 < d-2 := by linarith
  have hx : 0 < x := by unfold x; positivity
  have a : 0 ≤ 1-2/d := by field_simp; linarith
  have b : 0 ≤ 1-2/(d+3) := by field_simp; linarith
  have rat : 1-2/(d+3) = (1-2/d)*(1+x) := by
    unfold x
    field_simp
    ring
  have mul : 1 ≤ (1+(h : ℝ)*x)*(1-2/(d+3)) := by
    unfold x
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right near (show 0 ≤ d+1 by linarith)]
  have big := mul.trans (mul_le_mul_of_nonneg_right (linear x (by linarith) h) b)
  rw [pow_succ, rat, mul_pow, mul_assoc, ← rat]
  simpa using mul_le_mul_of_nonneg_left big (pow_nonneg a h)

/-- Upper bound for the change of a power, including when x < y. -/
theorem power_loss {x y z : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (diff : x-y ≤ z) (m : ℕ) (hx' : 0 ≤ x) :
    x^m - y^m ≤ m*z := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have s := mul_le_mul_of_nonneg_right ih hx'
    have t := mul_le_mul_of_nonneg_left diff (pow_nonneg hy k)
    have u := mul_le_mul_of_nonneg_left hx (show 0 ≤ (k:ℝ)*z by positivity)
    have v := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) hy hy') hz
    linarith only [s,t,u,v]

theorem pair {u r : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1/4) (s : 0 ≤ r)
    (t : r ≤ 1) (m : ℕ) :
    ((1-4*u*(1-r))^m - ((1-2*u)^m)^2)/4 ≤ m*u*r := by
  rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
  have p : 0 ≤ (1-2*u)^2 := sq_nonneg _
  have q : (1-2*u)^2 ≤ 1 := by nlinarith
  have a : 1-4*u*(1-r) ≤ 1 := by nlinarith
  have b : 0 ≤ 1-4*u*(1-r) := by nlinarith
  have loss := power_loss a p q (show 0 ≤ 4*u*r by positivity)
    (by nlinarith) m b
  linarith only [loss]

/-- Selecting the first odd block length past a target overshoots by
at most two bucket marginals. -/
theorem overshoot {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1/2) (m : ℕ) :
    one u (m+2) - one u m ≤ 2*u := by
  rw [one_formula,one_formula,pow_add]
  have a : 0 ≤ 1-2*u := by linarith
  have b : (1-2*u)^m ≤ 1 := pow_le_one₀ a (by linarith)
  nlinarith [mul_nonneg (sq_nonneg u) (pow_nonneg a m), mul_le_mul_of_nonneg_left b lo]

/-- Integer comparisons for h = ceil(d/3). -/
def good (d : ℕ) := (d % 3 = 0 && d ≤ 24) || (d % 3 = 1 && d ≤ 76) ||
  (d % 3 = 2 && d ≤ 50)

def compareBias (d : ℕ) : Bool :=
  let h := (d+2)/3
  if good d then decide (10000*(d-2)^h < 4999*d^h)
  else decide (5002*d^h < 10000*(d-2)^h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cutoffs : ((List.range 80).drop 3).all compareBias = true := by decide +kernel

def poly (x : ℝ) : ℝ := 2 + 2*x + x^2

theorem poly_step (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (1-x)*poly (t+x) ≤ poly t := by
  rw [← sub_nonneg]
  have eq : poly t - (1-x)*poly (t+x) = x*((t+x)^2+x) := by unfold poly; ring
  rw [eq]
  exact mul_nonneg hx (add_nonneg (sq_nonneg _) hx)

theorem reciprocal (x : ℝ) (hx : 0 ≤ x) (small : x ≤ 1) (m : ℕ) :
    (1-x)^m * poly (m*x) ≤ 2 := by
  induction m with
  | zero => simp [poly]
  | succ m ih =>
    have s := mul_le_mul_of_nonneg_left (poly_step x (m*x) hx (by positivity))
      (pow_nonneg (sub_nonneg.mpr small) m)
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,mul_assoc]
    exact s.trans ih

theorem sound_two (p : ℝ) (m : ℕ) (odd : Odd m) (hp : 0 ≤ p)
    (mass : 43/100 ≤ m*(4*p/3)) : 1/4 < two p m := by
  rw [two_formula]
  by_cases large : 1 ≤ 4*p/3
  · have q := odd.pow_nonpos (sub_nonpos.mpr large)
    linarith
  have z : 0 ≤ (1-4*p/3)^m := pow_nonneg (by linarith) _
  have l : 3 < poly (m*(4*p/3)) := by unfold poly; nlinarith
  have h := reciprocal _ (by positivity : 0 ≤ 4*p/3) (le_of_not_ge large) m
  nlinarith only [l,h,z]

theorem compare_one (p u e : ℝ) (m h : ℕ) (odd : Odd m)
    (lo : 0 ≤ u) (hi : u ≤ 1/2) (err : 0 ≤ e) (small : e ≤ 1)
    (test : (1-e)*h*u ≤ p) :
    (1-(1-2*one u m)^h)/2 - h*e*(m*u) ≤ one p m := by
  rw [one_formula,one_formula,show 1-2*((1-(1-2*u)^m)/2) = (1-2*u)^m by ring]
  rw [← pow_mul,Nat.mul_comm m h,pow_mul]
  have q : 0 ≤ 1-2*u := by linarith
  have r := pow_nonneg q h
  by_cases huge : 1-2*p ≤ 0
  · have z := odd.pow_nonpos huge
    linarith [pow_nonneg r m, show 0 ≤ (h:ℝ)*e*(m*u) by positivity]
  have a : 1-2*p - (1-2*u)^h ≤ 2*e*h*u := by
    have h' := linear (-2*u) (by linarith) h
    rw [show 1 + -2*u = 1-2*u by ring] at h'
    linarith
  by_cases positive : 0 ≤ p
  · have z := power_loss (show 1-2*p ≤ 1 by linarith) r
      (pow_le_one₀ q (by linarith)) (by positivity) a m (by linarith)
    linarith
  · exact False.elim (positive (le_trans (mul_nonneg (mul_nonneg (by linarith) (by positivity)) lo) test))

/-- Average the whole covariance table. The index α can include the diagonal. -/
theorem average_pair {α : Type} [Fintype α] (r : α → ℝ) (u : ℝ) (m : ℕ)
    (lo : 0 ≤ u) (hi : u ≤ 1/4) (s : ∀ i, 0 ≤ r i) (t : ∀ i, r i ≤ 1)
    (avg : ∑ i, r i = (Fintype.card α : ℝ)*u) :
    ∑ i, ((1-4*u*(1-r i))^m - ((1-2*u)^m)^2)/4 ≤
      (Fintype.card α : ℝ)*m*u^2 := by
  calc
    _ ≤ ∑ i, (m : ℝ)*u*r i :=
      Finset.sum_le_sum fun i _ => pair lo hi (s i) (t i) m
    _ = _ := by rw [← Finset.mul_sum, avg]; ring

theorem after_cut {p u e q : ℝ} (m h : ℕ) (odd : Odd m)
    (lo : 0 ≤ u) (hi : u ≤ 1/2) (err : 0 ≤ e) (small : e ≤ 1)
    (test : (1-e)*h*u ≤ p) (ql : 0 ≤ q) (qh : q ≤ 1/2)
    (picked : q - 1/10^7 ≤ one u m) (mass : m*u ≤ 1)
    (size : (h:ℝ) ≤ 26) (acc : e ≤ 1/10^9)
    (gap : (1-2*q)^h ≤ 4999/10000) :
    1/4 + 1/25000 < one p m - 1/10^8 := by
  have z := compare_one p u e m h odd lo hi err small test
  have h₁ : 0 ≤ 1-2*one u m := by
    rw [one_formula]
    linarith [pow_nonneg (show 0 ≤ 1-2*u by linarith) m]
  have h₂ : 1-2*one u m ≤ 1 := by
    rw [one_formula]
    linarith [pow_le_one₀ (n := m) (show 0 ≤ 1-2*u by linarith) (by linarith)]
  have w := power_loss h₂ (show 0 ≤ 1-2*q by linarith) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 2/10^7) (by linarith) h h₁
  have loss : (h:ℝ)*e*(m*u) ≤ 26*(1/10^9)*1 :=
    mul_le_mul (mul_le_mul size acc err (by norm_num)) mass (by positivity) (by norm_num)
  linarith only [loss, gap, z, w, size]

#print axioms one_formula
#print axioms two_formula
#print axioms linear
#print axioms grow
#print axioms power_loss
#print axioms pair
#print axioms overshoot
#print axioms cutoffs
#print axioms poly_step
#print axioms reciprocal
#print axioms sound_two
#print axioms compare_one
#print axioms average_pair
#print axioms after_cut

end Syndrome
