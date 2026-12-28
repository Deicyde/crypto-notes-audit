import Counts
namespace Grid
open Occurrences

abbrev Pt := Fin 5 × Fin 5

def move (a b : Fin 5) (t : Pt) : Pt := (t.1 - a, t.2 - b)
def standard : List (Pt → Pt) := [move 1 0, move 0 1]
def three := standard ++ standard ++ standard
def half (a : Fin 5) := move a (0-a) :: move 1 1 :: three
def selected := standard ++ three

theorem first_zero : ∀ x y : Fin 5, signed (0,0) (half 1) (x,y) % 5 = 0 := by decide
theorem second_zero : ∀ x y : Fin 5, signed (0,0) (half 2) (x,y) % 5 = 0 := by decide
theorem standard_one : ∀ x y : Fin 5, signed (0,0) selected (x,y) % 5 = 1 := by decide

theorem first_missing :
    ∀ x y : Fin 5, (ways (0,0) (half 1) (x,y) = 0 ↔ x = 0 ∧ y = 4) := by decide

theorem second_complete :
    ∀ x y : Fin 5, 2 ≤ ways (0,0) (half 2) (x,y) := by decide

-- The multiset of the two halves, reordered with the four chosen standard
-- bases last. The two remaining standard bases are in the first eight positions.
def extra := [move 1 4, move 1 1, move 2 3, move 1 1] ++ standard ++ standard

theorem combined (t : Pt) :
    signed (0,0) (extra ++ selected) t % 5 = 0 ∧
    256 ≤ ways (0,0) (extra ++ selected) t := by
  have h : ∀ u : Pt, signed (0,0) selected u % 5 = 1 := fun u => standard_one u.1 u.2
  exact ⟨extra_kills _ h extra (by intro he; cases he) t,
         many_ways _ h (by decide) extra t⟩

#print axioms first_zero
#print axioms second_zero
#print axioms standard_one
#print axioms first_missing
#print axioms second_complete
#print axioms combined
end Grid
