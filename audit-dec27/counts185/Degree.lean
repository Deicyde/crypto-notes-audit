import Std

namespace Counts185

/-- Eight times the constant of a gadget of length n and right side a. -/
def gadget8 (n a : Nat) : Nat := 3*n^2 - n + 4*a*(n-1)

/-- M copies of the 512-part mixture, with u right-hand ones among M long
    constraints. Include eight times the 11*M honest violation contribution. -/
def honest8 (M u : Nat) : Nat :=
  88*M + gadget8 510 0 * (88*M) + gadget8 510 1 * (33*M) +
  gadget8 1020 0 * (390*M) + gadget8 5610 0 * (M-u) + gadget8 5610 1 * u

/-- The two numbers of auxiliary vertices at degrees 2040 and 11220. -/
def middle (M : Nat) := 390 * 510 * M
def long (M u : Nat) := 2805 * M + u

/-- Recover the scale from the count at degree 2040. -/
def scale (A : Nat) := A / (390 * 510)

/-- Twice J times the honest cost before its slack term. -/
def score (A C : Nat) := 335692444 * scale A + 5609 * C

theorem recover_scale (M : Nat) : scale (middle M) = M := by
  unfold scale middle
  omega

theorem recover_ones (M u : Nat) : long M u - 2805 * scale (middle M) = u := by
  rw [recover_scale]
  unfold long
  omega

theorem recover_score (M u : Nat) (h : u ≤ M) :
    honest8 M u = 4 * score (middle M) (long M u) := by
  unfold score
  rw [recover_scale]
  unfold long honest8 gadget8
  omega

/-- Numerators over 2^57. The slack contributes J/2^66 = M/2^57. -/
def rowNumerator (M u : Nat) := 2^54 * honest8 M u + M
def graphNumerator (A C : Nat) := 2^56 * score A C + scale A

theorem recover_numerator (M u : Nat) (h : u ≤ M) :
    rowNumerator M u = graphNumerator (middle M) (long M u) := by
  unfold rowNumerator graphNumerator
  rw [recover_scale, recover_score M u h]
  omega

theorem recover_bisection (M u : Nat) (h : u ≤ M) :
    rowNumerator M u / 2^57 = graphNumerator (middle M) (long M u) / 2^57 := by
  rw [recover_numerator M u h]

/-- The unreduced fraction of the sparsity threshold. H counts vertices of
    degree above 11220. The extra cost is 2*k² per row. -/
def sparsePair (J base H : Nat) : Nat × Nat :=
  (4 * (2^57 * (2 * 5610^2 * J) + base), 2^57 * H^2)

theorem recover_sparsity (M u H : Nat) (h : u ≤ M) :
    sparsePair (512 * M) (rowNumerator M u) H =
    sparsePair (512 * scale (middle M)) (graphNumerator (middle M) (long M u)) H := by
  rw [recover_scale, recover_numerator M u h]

#print axioms recover_scale
#print axioms recover_ones
#print axioms recover_score
#print axioms recover_numerator
#print axioms recover_bisection
#print axioms recover_sparsity

end Counts185
