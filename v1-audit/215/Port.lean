import Std

/- Integer inequalities for the contraction test. Write r = p/q and
   count the edges of an internal cut by c. -/
namespace Port215

theorem outside (L s e : Int)
    (dense : L * (s-1) < 2*e) (ports : Int) (degree : ports + 2*e ≤ L*s) :
    ports < L := by
  rw [Int.mul_sub, Int.mul_one] at dense
  omega

theorem share (L p q d c : Int) (dsmall : 2*d ≤ L) (cbig : L ≤ 2*c)
    (rate : (L-2)*p < 2*L*q) (qpos : 0 < q) (pbig : q ≤ p) :
    d*(p-q) < c*q+p := by
  have low := Int.mul_le_mul_of_nonneg_right dsmall (show 0 ≤ p-q by omega)
  have high := Int.mul_le_mul_of_nonneg_right cbig (show 0 ≤ q by omega)
  rw [Int.mul_assoc, Int.mul_sub L] at low
  rw [Int.mul_assoc] at high
  rw [Int.sub_mul, Int.mul_assoc] at rate
  omega

theorem integral_demand (p q c outgoing z b : Int) (pos : 0 < p)
    (slack : b < c*q + p) (cut : z*p ≤ outgoing*p - c*q + b) :
    z ≤ outgoing := by
  apply Classical.byContradiction; intro bad
  have cmp := Int.mul_le_mul_of_nonneg_right
    (show outgoing+1 ≤ z by omega) (show 0 ≤ p by omega)
  rw [Int.add_mul, Int.one_mul] at cmp
  omega

theorem threshold (m c d : Int) (m2 : 2 ≤ m) (internal : m ≤ c) (small : d ≤ m) :
    d*(m+1) ≤ c*(m-1) + 2*m := by
  have a := Int.mul_le_mul_of_nonneg_right small (show 0 ≤ m+1 by omega)
  have b := Int.mul_le_mul_of_nonneg_right internal (show 0 ≤ m-1 by omega)
  rw [Int.mul_add m, Int.mul_one] at a
  rw [Int.mul_sub m, Int.mul_one] at b
  omega

theorem first_failure (m : Int) (m2 : 2 ≤ m) :
    m*(m+1) - m*(m-1) = 2*m ∧
    (m+1)*(m+1) > m*(m+1) ∧
    (m+1)*(m+1) - 2*m = m*m+1 := by
  rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one, Int.mul_sub, Int.mul_one]
  omega

#print axioms outside
#print axioms share
#print axioms integral_demand
#print axioms threshold
#print axioms first_failure
end Port215
