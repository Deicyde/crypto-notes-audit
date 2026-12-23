import Std

/- A finite check of the reading that uses the original one-step law in
note 196. The paper's corollary requires positive definiteness. This is
a standalone enumeration of four positions, not an import of Mathlib. -/
namespace FourPoints

abbrev Perm4 := Nat × Nat × Nat × Nat
def all : List Perm4 :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).flatMap fun c => (List.range 4).filterMap fun d =>
      if a != b && a != c && a != d && b != c && b != d && c != d then
        some (a, b, c, d)
      else none

def applyAt (g : Perm4) : Nat → Nat
  | 0 => g.1
  | 1 => g.2.1
  | 2 => g.2.2.1
  | _ => g.2.2.2

def compose (g x : Perm4) : Perm4 :=
  (applyAt g x.1, applyAt g x.2.1, applyAt g x.2.2.1, applyAt g x.2.2.2)
def moves := all.filter fun g =>
  ((List.range 4).filter fun i => applyAt g i != i).length != 2
def swap (x : Perm4) : Perm4 := (x.2.1, x.1, x.2.2.1, x.2.2.2)

-- Count ordered (move, tuple) pairs producing the named reordering.
def hits (reorder : Perm4 → Perm4) :=
  (moves.map fun g => (all.filter fun x => compose g x == reorder x).length).sum

-- A permutation can fix a tuple listing all four points only if it is the identity.
def returningPairs :=
  (moves.map fun g => (moves.filter fun h => compose g h == (0,1,2,3)).length).sum

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem sizes : all.length = 24 ∧ moves.length = 18 := by decide +kernel
theorem fixed : hits id = 24 := by decide +kernel
theorem swapped : hits swap = 0 := by decide +kernel
theorem returns : returningPairs = 18 := by decide +kernel
-- Clear the positive denominator 2 * 18². The two rearrangements of the
-- first half are the identity and the swap. This strict inequality is
-- the reverse of the claimed bound if it is applied to the ordinary walk.
theorem ordinary_walk :
    (hits id)^2 + (hits swap)^2 < 2 * all.length * returningPairs := by
  rw [fixed, swapped, sizes.1, returns]
  decide

#print axioms sizes
#print axioms fixed
#print axioms swapped
#print axioms returns
#print axioms ordinary_walk

-- In the comparison walk each ordered pair (g,h) has probability 1/324.
-- Its move is g⁻¹h. For fixed g and p there is exactly one possible h,
-- namely g p. Count it precisely when h is allowed.
def mass (p : Perm4) : Nat :=
  (moves.filter fun g => moves.contains (compose g p)).length

def preimage (p : Perm4) (i : Nat) : Nat :=
  if p.1 == i then 0 else if p.2.1 == i then 1 else if p.2.2.1 == i then 2 else 3

def inverse (p : Perm4) : Perm4 :=
  (preimage p 0, preimage p 1, preimage p 2, preimage p 3)

-- The unique permutation sending the arrangement x to its reordering is
-- reorder(x) x⁻¹. To return in two comparison steps, the second permutation
-- must undo the first.
def pairedHits (reorder : Perm4 → Perm4) : Nat :=
  (all.map fun x => mass (compose (reorder x) (inverse x))).sum

def pairedReturns : Nat :=
  (all.map fun p => mass p * mass (inverse p)).sum

theorem paired_mass : (all.map mass).sum = 324 := by decide +kernel
theorem paired_fixed : pairedHits id = 432 := by decide +kernel
theorem paired_swapped : pairedHits swap = 288 := by decide +kernel
theorem paired_returns : pairedReturns = 4440 := by decide +kernel
theorem comparison_walk :
    2 * all.length * pairedReturns ≤ (pairedHits id)^2 + (pairedHits swap)^2 := by
  rw [sizes.1, paired_returns, paired_fixed, paired_swapped]
  decide

#print axioms paired_mass
#print axioms paired_fixed
#print axioms paired_swapped
#print axioms paired_returns
#print axioms comparison_walk
#eval Lean.versionString
end FourPoints
