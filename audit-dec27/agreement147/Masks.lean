import Std

/-! A two-gate output with four or more changes on some maximal
    chain in every global input orientation. No gate-tuple shortcut. -/
namespace Masks147

def bit (x i : Nat) : Nat := (x.testBit i).toNat

def left (x : Nat) := bit x 0 + bit x 1 + bit x 2 + bit x 3
def right (x : Nat) := bit x 4 + bit x 5

def lower (x : Nat) : Nat := if left x + right x ≥ 2 then 1 else 0

/-- i - j - 6g ≥ -3, rearranged to avoid truncated subtraction. -/
def output (x : Nat) : Bool := decide (left x + 3 ≥ right x + 6 * lower x)

def changes (x : Nat) : List Nat → Nat
  | [] => 0
  | i :: tail =>
    let y := x ^^^ (2^i)
    (output x != output y).toNat + changes y tail

/-- A witness ordering of the six coordinate flips, indexed by the
    vertex from which the reoriented chain starts. -/
def order : Nat → List Nat
  | 0 => [0,1,2,4,3,5]
  | 1 => [1,0,2,3,4,5]
  | 2 => [0,1,2,3,4,5]
  | 3 => [0,4,1,5,2,3]
  | 4 => [0,2,1,3,4,5]
  | 5 => [0,4,2,5,1,3]
  | 6 => [1,4,2,5,0,3]
  | 7 => [0,1,3,2,4,5]
  | 8 => [0,3,1,2,4,5]
  | 9 => [0,4,3,5,1,2]
  | 10 => [1,4,3,5,0,2]
  | 11 => [0,1,2,3,4,5]
  | 12 => [2,4,3,5,0,1]
  | 13 => [0,2,1,3,4,5]
  | 14 => [1,2,0,3,4,5]
  | 15 => [0,1,2,4,3,5]
  | 16 => [0,4,1,2,5,3]
  | 17 => [4,1,0,2,3,5]
  | 18 => [4,0,1,2,3,5]
  | 19 => [4,0,5,1,2,3]
  | 20 => [4,0,2,1,3,5]
  | 21 => [4,0,5,2,1,3]
  | 22 => [4,1,5,2,0,3]
  | 23 => [4,0,1,3,2,5]
  | 24 => [4,0,3,1,2,5]
  | 25 => [4,0,5,3,1,2]
  | 26 => [4,1,5,3,0,2]
  | 27 => [4,0,1,2,3,5]
  | 28 => [4,2,5,3,0,1]
  | 29 => [4,0,2,1,3,5]
  | 30 => [4,1,2,0,3,5]
  | 31 => [0,4,1,2,5,3]
  | 32 => [0,5,1,2,4,3]
  | 33 => [5,1,0,2,3,4]
  | 34 => [5,0,1,2,3,4]
  | 35 => [5,0,4,1,2,3]
  | 36 => [5,0,2,1,3,4]
  | 37 => [5,0,4,2,1,3]
  | 38 => [5,1,4,2,0,3]
  | 39 => [5,0,1,3,2,4]
  | 40 => [5,0,3,1,2,4]
  | 41 => [5,0,4,3,1,2]
  | 42 => [5,1,4,3,0,2]
  | 43 => [5,0,1,2,3,4]
  | 44 => [5,2,4,3,0,1]
  | 45 => [5,0,2,1,3,4]
  | 46 => [5,1,2,0,3,4]
  | 47 => [0,5,1,2,4,3]
  | 48 => [4,0,5,1,2,3]
  | 49 => [4,5,1,0,2,3]
  | 50 => [4,5,0,1,2,3]
  | 51 => [0,1,4,2,5,3]
  | 52 => [4,5,0,2,1,3]
  | 53 => [0,2,4,1,5,3]
  | 54 => [1,2,4,0,5,3]
  | 55 => [4,5,0,1,3,2]
  | 56 => [4,5,0,3,1,2]
  | 57 => [0,3,4,1,5,2]
  | 58 => [1,3,4,0,5,2]
  | 59 => [4,5,0,1,2,3]
  | 60 => [2,3,4,0,5,1]
  | 61 => [4,5,0,2,1,3]
  | 62 => [4,5,1,2,0,3]
  | 63 => [4,0,5,1,2,3]
  | _ => []

def maximal (p : List Nat) : Prop :=
  p.length = 6 ∧ ∀ i : Fin 6, i.val ∈ p

instance (p : List Nat) : Decidable (maximal p) := by unfold maximal; infer_instance

theorem every_mask : ∀ m : Fin 64, maximal (order m.val) ∧
    4 ≤ changes m.val (order m.val) := by decide +kernel

def correct (x : Nat) : Bool := output x == ((left x + right x) % 2 == 1)

theorem agreement : ((List.range 64).filter correct).length = 42 := by decide +kernel

#print axioms every_mask
#print axioms agreement
end Masks147
