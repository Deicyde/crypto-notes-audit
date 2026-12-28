import Std

namespace Boundary

/-- n is the domain cardinality. q counts nonzero discrepancies. -/
theorem sparse_threshold {n q : Nat} (large : 12 ≤ n) (cap : q+5 ≤ 3*n) :
    9*q < 2*(n*n) := by
  let a := n - 12
  have e : n = a + 12 := by unfold a; omega
  rw [e] at cap ⊢
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- If fewer than one in ten values is wrong, two or more nonzero errors
    would already exceed the threshold. -/
theorem one_error {n k q : Nat} (nonzero : 0 < k) (small : 10*k < n)
    (charged : 3*(k*n) ≤ q + 6*(k*k)) (cap : q+5 ≤ 3*n) : k = 1 := by
  by_cases many : 2 ≤ k
  · have a := Nat.mul_le_mul_left k (Nat.le_of_lt small)
    rw [Nat.mul_left_comm k 10] at a
    have b := Nat.mul_le_mul_right n many
    omega
  · omega

theorem eleven_ball {t g q : Nat} (cap : q ≤ 27)
    (good : 121 ≤ g + 2*q) (most : g ≤ 11*t)
    (collision : g ≤ t*t + (11-t)*(11-t)) : 8 ≤ t := by
  by_cases b : 8 ≤ t
  · exact b
  · have : t = 7 := by omega
    subst t
    omega

theorem eleven_errors {k q : Nat} (cap : q ≤ 27) (nonzero : 0 < k)
    (initial : 2*(k*11) ≤ 3*q) (charge : 3*(k*11) ≤ q + 6*(k*k)) : k = 1 := by
  have s : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases s with h|h|h <;> subst k <;> omega

theorem singleton_count {n : Nat} (h : 2 ≤ n) :
    3*(n-2) = 3*n-6 ∧ 3*(n-2)+1 = 3*n-5 ∧ 3*(n-1)+1 = 3*n-2 := by
  omega

#print axioms sparse_threshold
#print axioms one_error
#print axioms eleven_ball
#print axioms eleven_errors
#print axioms singleton_count
end Boundary
