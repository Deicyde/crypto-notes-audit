import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

open Finset

namespace Balance

/-- One hyperbolic plane. The first and second bits are the two coordinates. -/
def term (a b c : Bool × Bool) : Bool :=
  (a.1 && b.1 && c.2) ^^ (a.1 && b.2 && c.1) ^^ (a.2 && b.1 && c.1)

theorem symmetric : ∀ a b c, term a b c = term b a c ∧ term a b c = term a c b := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem plane : ∀ a b, (term a a b ^^ term a b b) =
    ((a.1 && b.2) ^^ (a.2 && b.1)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A repeated difference in an elementary 2-group is minus twice the
first difference. Hence the two patterns agree, also for circle values. -/
theorem repeat_diff {G A : Type} [AddCommGroup G] [AddCommGroup A]
    (two : ∀ x : G, x+x=0) (P : G → A) (x a b : G) :
    let D := fun (s : G) (Q : G → A) y => Q (y+s) - Q y
    D b (D a (D a P)) x = D b (D b (D a P)) x := by
  dsimp
  simp only [add_assoc, two, add_zero]
  rw [add_comm b a]
  abel

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Parseval on the simultaneous sign eigenspaces, one real coordinate. -/
theorem parseval (H : I → I → ℝ)
    (orth : ∀ i j, ∑ t, H t i * H t j = if i=j then (Fintype.card I : ℝ) else 0)
    (z : I → ℝ) :
    ∑ t, (∑ i, H t i * z i)^2 = Fintype.card I * ∑ i, (z i)^2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have each (j : I) :
      (∑ t, H t j * z j * (H t i * z i)) =
        (if j=i then (Fintype.card I : ℝ) else 0) * (z j * z i) := by
    rw [← orth, sum_mul]
    exact sum_congr rfl fun t _ => by ring
  simp only [each, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- Average first over one isotropic subgroup, then over the dual
translations. The two real coordinates encode complex inner products. -/
theorem orbit (H : I → I → ℝ)
    (orth : ∀ i j, ∑ t, H t i * H t j = if i=j then (Fintype.card I : ℝ) else 0)
    (m : I → ℝ) (mass : (∑ i, m i)^2 ≤ 1)
    (shift : I → I ≃ I) (u v : I → I → ℝ)
    (cs : ∀ b i, (u b i)^2 + (v b i)^2 ≤ m i * m (shift i b)) :
    (∑ b, ∑ t, ((∑ i, H t i * u b i)^2 + (∑ i, H t i * v b i)^2)) ≤
      (Fintype.card I : ℝ) := by
  have overlap : (∑ b, ∑ i, m i * m (shift i b)) = (∑ i, m i)^2 := by
    rw [sum_comm, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, Equiv.sum_comp]
  simp only [sum_add_distrib, parseval H orth]
  rw [← mul_sum, ← mul_sum, ← mul_add, ← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _)).trans (mul_one _).le
  refine le_trans ?_ (overlap.trans_le mass)
  refine sum_le_sum fun b _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => cs b i

variable {D X : Type} [Fintype D] [Fintype X]

/-- A fixed frequency contributes at most the zero-frequency average.
After interchanging the cube directions its coefficients are U² fourth powers. -/
theorem fixed (weight : D → ℝ) (sign : D → ℝ)
    (pos : ∀ c, 0 ≤ weight c) (one : ∀ c, sign c ≤ 1) :
    (∑ c, weight c * sign c) ≤ ∑ c, weight c := by
  exact sum_le_sum fun c _ => mul_le_of_le_one_right (pos c) (one c)

/-- Nonnegative Fourier energies, one chosen frequency for every pair
of directions. The bound for a constant frequency is only on the sum. -/
theorem select (E : X → I → ℝ) (pick : X → I) (Z : ℝ)
    (nonneg : ∀ x i, 0 ≤ E x i) (bound : ∀ i, ∑ x, E x i ≤ Z) :
    (∑ x, E x (pick x)) ≤ Fintype.card I * Z := by
  calc
    _ ≤ ∑ x, ∑ i, E x i := sum_le_sum fun x _ =>
      single_le_sum (fun i _ => nonneg x i) (mem_univ (pick x))
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (fun i _ => bound i)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])

/-- w and z are the eighth powers of the twisted norms. The number of
frequencies is M squared when the alternating defect has rank 2 log₂ M. -/
theorem repair (M w z : ℝ) (mp : 0 ≤ M) (wp : 0 ≤ w) (zp : 0 ≤ z)
    (rank : M*w ≤ 1) (loss : w ≤ M^2*z) : w^3 ≤ z := by
  calc
    w^3 = w*w^2 := by ring
    _ ≤ (M^2*z)*w^2 := mul_le_mul_of_nonneg_right loss (sq_nonneg _)
    _ = z*(M*w)^2 := by ring
    _ ≤ z*1^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg mp wp) rank 2) zp
    _ = z := by ring

/-- Replace one slot at a time. The independent frequency estimate costs
q per slot on the powered average, where q is the index of the subspace. -/
theorem project (q w u v z : ℝ) (hq : 0 ≤ q)
    (first : w ≤ q*u) (second : u ≤ q*v) (third : v ≤ q*z) :
    w ≤ q^3*z := by
  calc
    w ≤ q*u := first
    _ ≤ q*(q*v) := mul_le_mul_of_nonneg_left second hq
    _ ≤ q*(q*(q*z)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left third hq) hq
    _ = q^3*z := by ring

theorem symmetric_budget (q w z : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (size : q*w^24 ≤ 1) (projected : w ≤ q^3*z) : w^73 ≤ z := by
  calc
    w^73 = w*w^72 := by ring
    _ ≤ q^3*z*w^72 := mul_le_mul_of_nonneg_right projected (by positivity)
    _ = z*(q*w^24)^3 := by ring
    _ ≤ z*1^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size 3) hz
    _ = z := by ring

set_option exponentiation.threshold 1500 in
set_option maxRecDepth 4096 in
/-- Exact separation of the two pairs of disclosed thresholds. -/
theorem candidate_bounds :
    (4:ℕ)^240 < 2^104*3^240 ∧ 2^97*3^240 < 4^240 ∧
    (4:ℕ)^1400 < 2^584*3^1400 ∧ 2^577*3^1400 < 4^1400 := by
  decide

#print axioms project
#print axioms symmetric_budget
#print axioms candidate_bounds
#print axioms symmetric
#print axioms plane
#print axioms repeat_diff
#print axioms parseval
#print axioms orbit
#print axioms fixed
#print axioms select
#print axioms repair

end Balance
