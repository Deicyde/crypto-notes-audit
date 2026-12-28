import Std

namespace Robust

/-- n samples. At least n²−2q ordered pairs are close. Let t and b count
    the samples in concentric balls of radii 2r and 4r. Inside the larger
    ball the degree is at most t, and outside it the degree is at most n−t. -/
theorem ball {n t b g q : Nat}
    (sparse : 9*q < 2*(n*n)) (good : n*n ≤ g + 2*q)
    (nested : t ≤ b) (size : b ≤ n)
    (allRows : g ≤ n*t) (splitRows : g ≤ b*t + (n-b)*(n-t)) :
    2*n < 3*b := by
  have dense : 5*(n*n) < 9*g := by omega
  have large : n < 2*t := by
    by_cases small : 2*t ≤ n
    · have hi := Nat.mul_le_mul_left n small
      rw [Nat.mul_left_comm n 2 t] at hi
      omega
    · omega
  by_cases short : 3*b ≤ 2*n
  · have split : b*t + (n-b)*(n-t) = n*(n-t) + b*(2*t-n) := by
      have e := Nat.add_mul b (n-b) (n-t)
      rw [Nat.add_sub_of_le size] at e
      have k := Nat.mul_add b (n-t) (2*t-n)
      rw [show n-t+(2*t-n) = t by omega] at k
      omega
    rw [split] at splitRows
    have cut := Nat.mul_le_mul_right (2*t-n) short
    rw [Nat.mul_assoc, Nat.mul_assoc 2] at cut
    have tight := Nat.mul_le_mul_left n (show 3*t ≤ 2*n by omega)
    rw [Nat.mul_left_comm n 3, Nat.mul_left_comm n 2] at tight
    have first := Nat.mul_add n (n-t) (2*t-n)
    rw [show n-t+(2*t-n) = t by omega] at first
    have second := Nat.mul_add n (n-t) t
    rw [Nat.sub_add_cancel (by omega : t ≤ n)] at second
    omega
  · omega

theorem intersect {n a b c : Nat} (one : 3*a < n) (two : 3*b < n) (three : 3*c < n) :
    a+b+c < n := by omega

theorem robustness_constant {r d : Nat} (le : d ≤ 5*r + 20000001*(12*r)) :
    d ≤ 240000017*r := by omega

/-- If one of three error matrices is nonzero, its rank is charged to the
    defect. With two or more, the six pair terms pay for all three ranks. -/
def cross (a b : Nat) := if b = 0 then 0 else a

theorem charge {a b c d : Nat} (one : a ≤ d+b+c) (two : b ≤ d+a+c)
    (three : c ≤ d+a+b) :
    a+b+c ≤ d+cross a b+cross a c+cross b a+cross b c+cross c a+cross c b := by
  unfold cross
  split <;> split <;> split <;> omega

/-- k nonzero errors on n points. m is the sum of error ranks, q the
    count of nonzero discrepancies and R the sum of discrepancy ranks. -/
theorem thin {n k q : Nat} (sparse : 9*q < 2*(n*n))
    (initial : 2*(k*n) ≤ 3*q) (charge_count : 3*(k*n) ≤ q + 6*(k*k)) :
    10*k < n := by
  have small : 3*k < n := by
    by_cases h : n ≤ 3*k
    · have sq := Nat.mul_le_mul_right n h
      rw [Nat.mul_assoc] at sq
      omega
    · omega
  by_cases h : n ≤ 10*k
  · let x := n-3*k
    have val : n = 3*k+x := by unfold x; omega
    have bound : x ≤ 7*k := by omega
    have sq := Nat.mul_le_mul_left x bound
    rw [Nat.mul_left_comm x 7 k, Nat.mul_comm x k] at sq
    rw [val] at sparse charge_count
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm x 3,
      Nat.mul_comm x k, Nat.mul_left_comm k 3] at sparse charge_count
    omega
  · omega

theorem enough_for_rounding {n k m R : Nat} (small : 10*k < n)
    (sparse : 9*R < 2*(n*n)) (charge_rank : 3*(m*n) ≤ R + 6*(m*k)) :
    4*m < n := by
  have a := Nat.mul_le_mul_left m (Nat.le_of_lt small)
  rw [Nat.mul_left_comm m 10 k] at a
  by_cases no : n ≤ 4*m
  · have b := Nat.mul_le_mul_right n no
    rw [Nat.mul_assoc] at b
    omega
  · omega

theorem unique_affine {n k dist loss : Nat} (small : 10*k < n)
    (positive : 0 < dist) (bound : n*loss ≤ 3*(k*dist)) : 2*loss < dist := by
  have one := Nat.mul_lt_mul_of_pos_right small positive
  rw [Nat.mul_assoc] at one
  by_cases no : dist ≤ 2*loss
  · have two := Nat.mul_le_mul_left n no
    rw [Nat.mul_left_comm n 2 loss] at two
    omega
  · omega

#print axioms ball
#print axioms intersect
#print axioms robustness_constant
#print axioms charge
#print axioms thin
#print axioms enough_for_rounding
#print axioms unique_affine
end Robust
