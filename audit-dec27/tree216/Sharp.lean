import Init

/- Arithmetic in the label agreement test. A = 1/a and a = 2^(-416). -/
namespace LabelAgreement
def A : Nat := 2 ^ 416
def sites (r : Nat) : Nat := 3 * 2 ^ r - 2
def num : Nat := 4087 ^ (2 ^ 18)
def den : Nat := 4096 ^ (2 ^ 18)

theorem smallTail : 103 ^ 2 * den < 100 ^ 2 * num * A ^ 2 := by decide +kernel
theorem largeTail : 100 ^ 2 * num * A ^ 2 < 104 ^ 2 * den := by decide +kernel
theorem variance : 3 * 104 ^ 2 < 4 * 100 ^ 2 ∧ 4 * 64 < A ^ 2 := by decide +kernel
theorem firstMoment : 138 ^ 2 * 22 < 6 * 7 * 100 ^ 2 ∧ 6 * 100 ^ 2 < 142 ^ 2 * 3 := by decide +kernel
theorem shortMoment : 14000 * A + 4000 * 10000 < 103 * 138 * A ∧
    104 * 142 < 15000 := by decide +kernel
theorem normalDenom : 42 ^ 2 < 2 * 3 * 3 * 10 ^ 2 ∧
    2 * 22 * 302 * 10 ^ 2 < 44 ^ 2 * 7 * 100 := by decide +kernel
theorem central : 33 ^ 2 < 6 * 1000 ∧ 22 * 44 * 1000 < 999 * 100 * 10 := by decide +kernel
theorem outer : (115000 + 64) * 10 < 18 * 64000 ∧ 18 ^ 2 = 6 * 54 ∧
    13 * 44 * (6 * 100 ^ 3) <
      (6 * 100 ^ 3 + 3 * 54 ^ 2 * 100 - 6 * 54 * 100 ^ 2 - 54 ^ 3) * 100 * 10 := by decide +kernel
theorem endpoint254 : sites 254 * 3 * 15 * 10 * 2 ^ 160 < A * 10 * 42 := by decide +kernel
theorem endpoint255 : 1000 * A ^ 2 + 1000 * 576 * (sites 255) ^ 2 * 2 ^ 160 <
    sites 255 * (22 + 2 * 13) * 14 * A * 2 ^ 160 := by decide +kernel

#print axioms smallTail
#print axioms largeTail
#print axioms variance
#print axioms firstMoment
#print axioms shortMoment
#print axioms normalDenom
#print axioms central
#print axioms outer
#print axioms endpoint254
#print axioms endpoint255
end LabelAgreement
