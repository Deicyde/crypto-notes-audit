import Std

/- Note 196, the one-point mixing definition with all denominators cleared.
   This standalone calculation enumerates the five moves from every starting
   point. The accompanying Python check also verifies group generation. -/
namespace FixedPoints

abbrev Move := Fin 5 → Fin 5
def cycle (x : Fin 5) := x + 1
def back (x : Fin 5) := x - 1
def swap : Move := fun i => match i with
  | 3 => 4
  | 4 => 3
  | i => i

def otherA : Move := fun i => match i with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3

def otherB : Move := fun i => match i with
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2

def moves (last : Move) : List Move := [id, cycle, back, swap, last]
def points := List.finRange 5
def count (last : Move) (x y : Fin 5) : Nat :=
  ((moves last).filter (fun g => g x == y)).length
def diagonal (last : Move) := points.map (fun x => count last x x)
def collisions (last : Move) :=
  (points.map fun x => (points.map fun y => (count last x y) ^ 2).sum).sum
def mixes (last : Move) : Bool := decide (collisions last ≤ 2 * (moves last).length ^ 2)
def agreement (last : Move) := (points.map fun x =>
  ((moves last).map fun g => ((moves last).filter fun h => g x == h x).length).sum).sum
def quadratic (last : Move) : Int :=
  (count last 3 3 : Int) + count last 4 4 - count last 3 4 - count last 4 3

theorem same_diagonal : diagonal otherA = [3,2,2,1,1] ∧ diagonal otherB = diagonal otherA := by decide
theorem scores : collisions otherA = 51 ∧ collisions otherB = 39 := by decide
theorem different_verdicts : mixes otherA = false ∧ mixes otherB = true := by decide
theorem cross_check : agreement otherA = collisions otherA ∧ agreement otherB = collisions otherB := by decide
theorem negative_forms : quadratic otherA = -4 ∧ quadratic otherB = -2 := by decide

#print axioms same_diagonal
#print axioms scores
#print axioms different_verdicts
#print axioms cross_check
#print axioms negative_forms
#eval Lean.versionString
end FixedPoints
