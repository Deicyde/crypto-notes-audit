import Std

/-!
For t = n−1 or t = n, a permutation is determined by its image of
any ordered t-tuple. There are n! choices of starting tuple. For a
walk on one parity class of size N=n!/2, with one integer count per
element (including zeros), the collision score is 2N ∑ cᵢ² / (∑ cᵢ)².
This file verifies the finite arithmetic after this identification.
-/
namespace Endpoint

def squares (xs : List Int) : Int := (xs.map fun a => a*a).sum

def deviation (xs : List Int) (N T : Int) : Int :=
  squares (xs.map fun a => N*a-T)

theorem expand (xs : List Int) (N T : Int) :
    deviation xs N T =
      N*N*squares xs - 2*N*T*xs.sum + (xs.length : Int)*T*T := by
  induction xs with
  | nil => simp [deviation, squares, Int.mul_zero, Int.zero_mul]
  | cons a xs ih =>
    change (N*a-T)*(N*a-T) + deviation xs N T =
      N*N*(a*a + squares xs) - 2*N*T*(a+xs.sum) + ((xs.length + 1 : Nat) : Int)*T*T
    rw [ih, Int.natCast_add]
    grind

theorem identity (xs : List Int) :
    deviation xs xs.length xs.sum =
      (xs.length : Int) * ((xs.length : Int) * squares xs - xs.sum*xs.sum) := by
  rw [expand]
  grind


theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem deviation_nonneg (xs : List Int) (N T : Int) : 0 ≤ deviation xs N T := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih => exact Int.add_nonneg (square_nonneg (N*a-T)) ih

theorem deviation_zero (xs : List Int) (N T : Int) :
    deviation xs N T = 0 ↔ ∀ c ∈ xs, N*c = T := by
  induction xs with
  | nil => simp [deviation, squares]
  | cons a xs ih =>
    have head := square_nonneg (N*a-T)
    have tail := deviation_nonneg xs N T
    have split_zero : deviation (a::xs) N T = 0 ↔
        (N*a-T)*(N*a-T) = 0 ∧ deviation xs N T = 0 := by
      change (N*a-T)*(N*a-T) + deviation xs N T = 0 ↔ _
      omega
    rw [split_zero, Int.mul_eq_zero, or_self, ih]
    simp [Int.sub_eq_zero]

def numerator (xs : List Int) : Int := 2 * ((xs.length : Int) * squares xs)
def denominator (xs : List Int) : Int := xs.sum * xs.sum
def uniform (xs : List Int) : Prop := ∀ c ∈ xs, (xs.length : Int) * c = xs.sum

/-- The score is at least two, and the threshold of two is met exactly
by equal weights on every slot of the parity class. Counts from a walk
are nonnegative, but the arithmetic only needs a positive total. -/
theorem endpoint (xs : List Int) (pos : 0 < xs.sum) :
    2 * denominator xs ≤ numerator xs ∧
    (numerator xs ≤ 2 * denominator xs ↔ uniform xs) := by
  have len : 0 < (xs.length : Int) := by
    cases xs with
    | nil => simp at pos
    | cons _ _ => simp only [List.length_cons]; omega
  have nz : (xs.length : Int) ≠ 0 := by omega
  have lower := deviation_nonneg xs xs.length xs.sum
  rw [identity] at lower
  have core : 0 ≤ (xs.length : Int)*squares xs - xs.sum*xs.sum := by
    apply Int.le_of_mul_le_mul_left _ len
    rwa [Int.mul_zero]
  have iff := deviation_zero xs xs.length xs.sum
  rw [identity, Int.mul_eq_zero, or_iff_right nz] at iff
  unfold numerator denominator uniform
  rw [← iff]
  omega

theorem unequal (xs : List Int) (pos : 0 < xs.sum)
    (a b : Int) (ha : a ∈ xs) (hb : b ∈ xs) (different : a ≠ b) :
    2 * denominator xs < numerator xs := by
  have len : (xs.length : Int) ≠ 0 := by
    have := List.length_pos_of_mem ha
    omega
  have fails : ¬ uniform xs := by
    intro h
    have diff : (xs.length : Int)*(a-b) = 0 := by
      rw [Int.mul_sub, h a ha, h b hb, Int.sub_self]
    have eq := (Int.mul_eq_zero.mp diff).resolve_left len
    omega
  have : ¬ numerator xs ≤ 2 * denominator xs := fun le => fails ((endpoint xs pos).2.mp le)
  omega

#print axioms identity
#print axioms deviation_zero
#print axioms endpoint
#print axioms unequal
end Endpoint
