import Std

namespace RankRows
variable {A : Type}

def total (w : A → Nat) (xs : List A) := (xs.map w).sum

theorem pointwise_sum (e : Nat) (d v w : A → Nat) (xs : List A)
    (fwd : ∀ i, e ≤ d i + v i + w i) (rev : ∀ i, d i ≤ e + v i + w i) :
    xs.length * e ≤ total d xs + total v xs + total w xs ∧
    total d xs ≤ xs.length * e + total v xs + total w xs := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have h := fwd i
    have k := rev i
    simp only [total, List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons] at *
    omega

theorem row_estimate (e : Nat) (d v w : A → Nat) (xs : List A)
    (fwd : ∀ i, e ≤ d i + v i + w i) (rev : ∀ i, d i ≤ e + v i + w i)
    (same : total v xs = total w xs) :
    xs.length * e ≤ total d xs + 2 * total w xs ∧
    total d xs ≤ xs.length * e + 2 * total w xs := by
  have h := pointwise_sum e d v w xs fwd rev
  omega

theorem worst {n e row mean r : Nat} (pos : 0 < n)
    (point : n*e ≤ row + 2*mean) (bound : row ≤ n*r)
    (good : mean ≤ 10000000 * (n*r)) : e ≤ 20000001 * r := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm n 20000001 r]
  omega

theorem nearest {n e m row : Nat}
    (point : n*e ≤ row + 2*m) (back : row ≤ n*e + 2*m)
    (small : 4*m < n) : (2*row+n)/(2*n) = e := by
  have p : 0 < 2*n := by omega
  have h : (2*row+n)/(2*n) < e+1 := by
    rw [Nat.div_lt_iff_lt_mul p, Nat.succ_mul e (2*n), Nat.mul_comm e (2*n), Nat.mul_assoc]
    omega
  have g : e ≤ (2*row+n)/(2*n) := by
    rw [Nat.le_div_iff_mul_le p, Nat.mul_comm e (2*n), Nat.mul_assoc]
    omega
  omega

/-- If a stricter cost is obtained in expectation over a nonempty finite list,
    at least one candidate improves the old cost. -/
theorem strict_choice (xs : List A) (cost : A → Nat) (old : Nat)
    (improvement : total cost xs < xs.length * old) :
    ∃ x ∈ xs, cost x < old := by
  induction xs with
  | nil => simp [total] at improvement
  | cons x xs ih =>
    by_cases h : cost x < old
    · exact ⟨x,List.mem_cons_self,h⟩
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at improvement
    obtain ⟨u,mem,lt⟩ := ih (by unfold total; omega)
    exact ⟨u,List.mem_cons_of_mem _ mem,lt⟩

#print axioms pointwise_sum
#print axioms row_estimate
#print axioms worst
#print axioms nearest
#print axioms strict_choice
end RankRows
