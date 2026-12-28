import Binary

/- A low-overhead completion of all odd-cut versus partial-matching
   entries. There is no upper bound on the coordinates of free edges.
   E indexes edges, with endpoint maps a and b. V indexes vertices.
   Rows are subsets X. Columns store a free partial matching P and the
   exposed vertices R. Only the written budgets and degree conditions
   below are used, so other choices satisfying them work as well. -/
noncomputable section
namespace MatchingSDP.Residual
open Matrix Finset Binary
open scoped Classical

variable {V E : Type} [Fintype E] (a b : E → V)

def cross (X : Finset V) : Finset E :=
  univ.filter fun e => ¬ (a e ∈ X ↔ b e ∈ X)

def internal (X : Finset V) : Finset E :=
  univ.filter fun e => a e ∈ X ∧ b e ∈ X

def degree (w : E → ℝ) (v : V) : ℝ :=
  ∑ e, ((if a e = v then w e else 0) + (if b e = v then w e else 0))

def paid (P : Finset E) (x : E → ℝ) (e : E) := if e ∈ P then (0 : ℝ) else x e

omit [Fintype E] in
theorem paid_nonneg (P : Finset E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (e : E) :
    0 ≤ paid P x e := by
  unfold paid
  split
  · exact le_rfl
  · exact hx _

theorem degree_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (v : V) :
    0 ≤ degree a b w v := by
  apply sum_nonneg
  intro e _
  exact add_nonneg (by split <;> first | exact hw e | exact le_rfl)
    (by split <;> first | exact hw e | exact le_rfl)

theorem exposed_degree (P : Finset E) (x : E → ℝ) (v : V)
    (free : ∀ e ∈ P, a e ≠ v ∧ b e ≠ v) :
    degree a b (paid P x) v = degree a b x v := by
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ P
  · simp [(free e h).1, (free e h).2]
  · simp only [paid, ite_eq_right h]

variable [Fintype V]

theorem balance (X : Finset V) (w : E → ℝ) :
    (∑ e ∈ cross a b X, w e) + (∑ e ∈ internal a b X, 2 * w e) +
      (∑ v ∈ univ \ X, degree a b w v) = 2 * ∑ e, w e := by
  have swap : (∑ v ∈ univ \ X, degree a b w v) =
      ∑ e, ((if a e ∈ X then 0 else w e) + (if b e ∈ X then 0 else w e)) := by
    unfold degree
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_add_distrib]
    by_cases h : a e ∈ X <;> by_cases g : b e ∈ X <;> simp [h,g]
  rw [swap, cross, internal, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : a e ∈ X <;> by_cases g : b e ∈ X <;> simp [h,g] <;> ring

def excess (P : Finset E) (R : Finset V) (x : E → ℝ) (v : V) : ℝ :=
  degree a b (paid P x) v - (if v ∈ R then 1 else 0)

omit [Fintype V] in
theorem excess_nonneg (P : Finset E) (R : Finset V) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (free : ∀ v ∈ R, ∀ e ∈ P, a e ≠ v ∧ b e ≠ v)
    (star : ∀ v ∈ R, 1 ≤ degree a b x v) (v : V) :
    0 ≤ excess a b P R x v := by
  unfold excess
  by_cases h : v ∈ R
  · rw [ite_eq_left h, exposed_degree a b P x v (free v h)]
    exact sub_nonneg.mpr (star v h)
  · rw [ite_eq_right h, sub_zero]
    exact degree_nonneg a b (paid_nonneg P hx) v

theorem correction (X : Finset V) (P : Finset E) (R : Finset V) (x : E → ℝ) (δ : ℝ) :
    ((∑ e ∈ cross a b X, x e) - 1) + (∑ e ∈ internal a b X, 2 * paid P x e) +
      (∑ v ∈ univ \ X, excess a b P R x v) + (R.card + 2 * δ - 2 * ∑ e, paid P x e) =
      ((X ∩ R).card : ℝ) - 1 + 2 * δ + ∑ e ∈ cross a b X ∩ P, x e := by
  have splitCost : (∑ e ∈ cross a b X, x e) =
      (∑ e ∈ cross a b X, paid P x e) + ∑ e ∈ cross a b X ∩ P, x e := by
    rw [← filter_mem_eq_inter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ P <;> simp [paid,h]
  have count : (∑ v ∈ univ \ X, if v ∈ R then (1 : ℝ) else 0) +
      ((X ∩ R).card : ℝ) = R.card := by
    have sets : (univ \ X).filter (· ∈ R) = R \ X := by ext; simp [and_comm]
    rw [← sum_filter, sets, sum_const, nsmul_eq_mul, mul_one, inter_comm X R]
    exact_mod_cast card_sdiff_add_card_inter R X
  unfold excess
  rw [sum_sub_distrib, splitCost]
  linarith only [count, balance a b X (paid P x)]

#print axioms paid_nonneg
#print axioms degree_nonneg
#print axioms exposed_degree
#print axioms balance
#print axioms excess_nonneg
#print axioms correction
end MatchingSDP.Residual
