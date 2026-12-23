import Std

/-!
An independent exact-integer specialization of note 148, Forrelation/Definitions.lean:21–42.
Index a length-eight Walsh matrix by the three bits of 0 through 7.
The unnormalized numerator is xᵀWy, so the final divisor is 8√8.
-/
namespace PaddedSigns

def sign (b : Bool) : Int := if b then -1 else 1

def coeff (i j : Nat) : Int :=
  (((List.range 3).map fun b => sign (i.testBit b && j.testBit b))).prod

def left : List Int := [1, 1, 1, 1, 1, -1, -1]
def right : List Int := [1, 1, 1, -1, 1, -1, -1]

def numerator (x y : List Int) : Int :=
  ((List.range 8).map fun i =>
    ((List.range 8).map fun j => x[i]! * coeff i j * y[j]!).sum).sum

def padded (a : Int) := numerator (left ++ [a]) (right ++ [a])

-- Squaring is valid for the yes comparison after checking nonnegativity.
def yes (s : Int) : Bool := decide (0 ≤ s ∧ 9 * 8^3 ≤ 25 * s^2)
def no (s : Int) : Bool := decide (10000 * s^2 ≤ 8^3)

theorem outputs : padded 1 = 0 ∧ padded (-1) = 16 := by decide +kernel
theorem opposite :
    no (padded 1) = true ∧ yes (padded (-1)) = true ∧
    no (padded (-1)) = false ∧ yes (padded 1) = false := by
  rw [outputs.1, outputs.2]
  decide

-- Seven signs contain an integer number of disagreeing positions.
-- Their dot product before normalization is 7 minus twice that number.
theorem no_orthogonality (disagreements : Int) : 7 - 2 * disagreements ≠ 0 := by omega

#eval (padded 1, padded (-1))
#print axioms outputs
#print axioms opposite
#print axioms no_orthogonality
end PaddedSigns
