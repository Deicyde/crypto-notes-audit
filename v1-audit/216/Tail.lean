import Init

/- Integer certificates only. No imports from the probability development. -/
namespace BisectionAudit

def tails : Nat := 2 ^ 18
def numerator : Nat := 4087 ^ tails
def denominator : Nat := 4096 ^ tails
def labels (radius : Nat) : Nat := 3 * 2 ^ radius - 2
def squaredLoss (radius : Nat) : Nat :=
  (36 * labels radius * 2 ^ 160) ^ 2 * numerator

theorem paperVariance : 3 * numerator * 2 ^ 828 < denominator := by decide +kernel
theorem singleLabel : 9 * numerator * 2 ^ 828 < denominator := by decide +kernel
theorem branchDeviation : numerator * 2 ^ 830 < denominator := by decide +kernel
theorem radius247 : 36 * labels 247 * 2 ^ 160 < 2 ^ 415 := by decide +kernel
theorem radius249 : squaredLoss 249 < denominator := by decide +kernel
theorem radius250 : denominator < squaredLoss 250 := by decide +kernel

#print axioms paperVariance
#print axioms singleLabel
#print axioms branchDeviation
#print axioms radius247
#print axioms radius249
#print axioms radius250

end BisectionAudit
