import Std

/-!
Arithmetic and support of the one-variable formula example for note 159.
This is an independent integer model of the sampled coefficients in ℚ.
It checks neither the upstream proof nor the general matrix rank estimate.
-/
namespace SamplerAudit

def coefficient (t : Int) : Int := -1 - (t - 1) * (t - 2) * (t - 3)

/-- A superset of the possible coefficients of the paper's sums of products
when all input parameters are positive integers. -/
inductive PositiveGridOutput : Int → Prop where
  | inactive : PositiveGridOutput 0
  | parameter (a : Int) (ha : 1 ≤ a) : PositiveGridOutput a
  | sum {a b : Int} : PositiveGridOutput a → PositiveGridOutput b → PositiveGridOutput (a + b)
  | product {a b : Int} : PositiveGridOutput a → PositiveGridOutput b → PositiveGridOutput (a * b)

theorem nonnegative {c : Int} (hc : PositiveGridOutput c) : 0 ≤ c := by
  induction hc with
  | inactive => decide
  | parameter a ha => omega
  | sum _ _ ha hb => omega
  | product _ _ ha hb => exact Int.mul_nonneg ha hb

theorem negative (t : Int) (ht : 1 ≤ t) : coefficient t < 0 := by
  by_cases h : t = 1 ∨ t = 2
  · rcases h with rfl | rfl <;> decide
  have h3 : 3 ≤ t := by omega
  have hp : 0 ≤ (t - 1) * (t - 2) * (t - 3) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  unfold coefficient
  omega

theorem disjoint (t : Int) (ht : 1 ≤ t) : ¬PositiveGridOutput (coefficient t) :=
  fun hc => Int.not_le.mpr (negative t ht) (nonnegative hc)

/-- The rank of the 1 × 1 matrix [1+c] over ℚ for an integer coefficient c. -/
def rank (c : Int) : Nat := if 1 + c = 0 then 0 else 1

theorem paperRank {c : Int} (hc : PositiveGridOutput c) : rank c = 1 := by
  have := nonnegative hc
  unfold rank
  split <;> omega

def grid : List Int := [1, 2, 3, 4, 5, 6]
theorem sample : grid.map coefficient = [-1, -1, -1, -7, -25, -61] := by decide
theorem halfRank : ((grid.map coefficient).map rank).sum * 2 = grid.length := by decide

#print axioms disjoint
#print axioms paperRank
#print axioms sample
#print axioms halfRank
#eval Lean.versionString
end SamplerAudit
