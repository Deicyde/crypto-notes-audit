import Std

namespace Grid147

def cut (t z : Nat) := if t ≤ z then 1 else 0

/-- The residual count belongs to one of three blocks. -/
theorem three_blocks (k w : Nat) (hw : w < 3*k) :
    cut k w + cut (2*k) w = w/k := by
  by_cases h : w < k
  · rw [Nat.div_eq_of_lt h]
    unfold cut
    split <;> split <;> omega
  by_cases h' : w < 2*k
  · have he : w/k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [he]
    unfold cut
    split <;> split <;> omega
  have he : w/k = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [he]
  unfold cut
  split <;> split <;> omega

/-- The second gate compares w = z+e with k+k*e.
    Equivalently its weight on e is 1-k. -/
theorem swap_bit (k z : Nat) (e : Bool) (hw : z+e.toNat < 3*k) :
    cut (2*k) (z+(k+1)*e.toNat) + cut (k+k*e.toNat) (z+e.toNat) =
      (z+e.toNat)/k := by
  rw [← three_blocks k _ hw]
  cases e
  · simp [Nat.add_comm]
  · simp only [Bool.toNat_true, Nat.mul_one]
    have h : cut (2*k) (z+(k+1)) = cut k (z+1) := by
      unfold cut
      split <;> split <;> omega
    rw [h, Nat.two_mul]

/-- Diagonal sums of the cut choices on a prefix square.
    A and B are sums of two selector values. T is the common sum of
    the two affine thresholds after subtracting the block offsets.
    M is the total primary weight, H is k*M. -/
theorem square {A B T M H : Int} (large : 2*M ≤ H) (pos : 0 < M)
    (first : H*A-2*M < T ∧ T ≤ H*A)
    (second : H*B-2*M < T ∧ T ≤ H*B) : A = B := by
  have hn : 0 ≤ H := by omega
  have le : A ≤ B := by
    apply Int.le_of_not_gt
    intro bad
    have m := Int.mul_le_mul_of_nonneg_left (show B+1 ≤ A by omega) hn
    rw [Int.mul_add, Int.mul_one] at m
    omega
  have ge : B ≤ A := by
    apply Int.le_of_not_gt
    intro bad
    have m := Int.mul_le_mul_of_nonneg_left (show A+1 ≤ B by omega) hn
    rw [Int.mul_add, Int.mul_one] at m
    omega
  omega

end Grid147

#print axioms Grid147.three_blocks
#print axioms Grid147.swap_bit
#print axioms Grid147.square
