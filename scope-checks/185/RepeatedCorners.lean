import Std

/-!
A finite instance of the address and parity formulas in note 185.
This is an independent specialization of the formulas, not a build of Mathlib
or the upstream project.

Choose a point x and abbreviate the four distinct variable names (x,p)
for p = 0, q, 1 and 1+q, with q any nonconstant linear form. With t = 0
the first coordinate is unchanged. With the first offset form q and
the other seven zero, only the lowest bit of a corner label matters.
-/
namespace RepeatedCorners

-- The 255 nonzero binary labels. Their order does not affect parity.
def labels := List.range' 1 255
def evenLabels := labels.filter (fun u => u % 2 == 0)
def oddLabels := labels.filter (fun u => u % 2 == 1)

set_option maxRecDepth 4096 in
theorem label_counts :
    labels.length = 255 ∧ evenLabels.length = 127 ∧ oddLabels.length = 128 := by
  decide

-- If all eight forms are zero, every label reads the original.
theorem only_original (a : Bool) : (labels.length * a.toNat) % 2 = a.toNat := by
  rw [label_counts.1]
  cases a <;> decide

-- The product test with both affine factors 1 and p=0 has RHS zero.
-- The two original variable names are 0 and 1. Their translates are q and 1+q.
def parity (a b c d : Bool) : Nat :=
  (evenLabels.length * a.toNat + oddLabels.length * b.toNat +
   evenLabels.length * c.toNat + oddLabels.length * d.toNat) % 2

-- One edge joins the variables named by 0 and 1.
def cutCost (a c : Bool) : Nat := if a = c then 0 else 1

theorem single_edge_ideal (a b c d : Bool) : cutCost a c = parity a b c d := by
  unfold parity
  rw [label_counts.2.1, label_counts.2.2]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#eval Lean.versionString
#eval (labels.length, evenLabels.length, oddLabels.length)
#print axioms label_counts
#print axioms only_original
#print axioms single_edge_ideal
end RepeatedCorners
