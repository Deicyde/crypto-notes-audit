import Std

/-!
A boundary case for note 185, extending the first example of audit #53.
Concrete enumeration over two variable names, both choices of RHS,
all four assignments. The centered pair sum is multiplied by four to
clear the mean's denominator. No imports from the audited project.
-/
namespace AbstractRows

def rows : List (List Bool) := [[false, false], [true, true], [false, false, true, true]]

def labeling (a b name : Bool) := if name then b else a

def parity (xs : List Bool) : Bool := xs.foldl (· ^^ ·) false

def sign (a : Bool) : Int := if a then -1 else 1

def centered (sum : Int) : List Bool → Int
  | [] => 0
  | x :: xs => (xs.map (fun y => 4 * sign (x ^^ y) - sum^2)).sum + centered sum xs

def errorNumerator (a b : Bool) : Int :=
  (rows.map (fun row => centered (sign a + sign b) (row.map (labeling a b)))).sum

def violations (a b rhs : Bool) : Nat :=
  rows.countP (fun row => parity (row.map (labeling a b)) != rhs)

theorem shortAndRepeated : ∀ row ∈ rows,
    row.length % 2 = 0 ∧ 2 ≤ row.length ∧ row.length ≤ 5610 ∧ ¬row.Nodup := by decide

theorem exactMix : ∀ a b : Bool, errorNumerator a b = 0 := by decide

theorem yesCase : ∃ a b : Bool, a ≠ b ∧ violations a b false = 0 := by decide

theorem noCase : ∀ a b : Bool, violations a b true = rows.length := by decide

#print axioms shortAndRepeated
#print axioms exactMix
#print axioms yesCase
#print axioms noCase

end AbstractRows
