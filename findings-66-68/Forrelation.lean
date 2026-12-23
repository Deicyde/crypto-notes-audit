import Std
/- Standalone arithmetic and finite identities for the accompanying written proofs. -/
namespace ForrelationAudit

theorem walshBit : ∀ i j u v : Bool,
    ((((i && j) ^^ (i && v)) ^^ (u && j)) ^^ (u && v)) =
      ((i ^^ u) && (j ^^ v)) := by decide

theorem twoTrials :
    2 * 32 * 25 ≤ 3 * (3 * 25 + 29 * 16) ∧
    3 * (3 * 40000 + 29 * 10201) ≤ 32 * 40000 := by decide

-- The discrete k=3 threshold is S=16 for yes and S=0 for no.
theorem eightEdges (s : Nat) :
    (9 * 8^3 ≤ 25 * (4*s)^2 ↔ 4 ≤ s) ∧
    (10000 * (4*s)^2 ≤ 8^3 ↔ s = 0) := by
  have h : (4*s)^2 = 16 * (s*s) := by simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [h]
  have h1 : 4 ≤ s → 16 ≤ s*s := fun h => Nat.mul_le_mul h h
  have h2 : s ≤ 3 → s*s ≤ 9 := fun h => Nat.mul_le_mul h h
  have h3 : 1 ≤ s → 1 ≤ s*s := fun h => Nat.mul_le_mul h h
  by_cases t : s = 0
  · subst s; decide
  have : 1 ≤ s*s := h3 (by omega)
  by_cases small : s ≤ 3
  · have := h2 small; omega
  · have := h1 (by omega); omega

-- If three nonnegative acceptance values share a denominator d and
-- interpolation holds, the lower bound follows after clearing denominators.
theorem riskBound (c r y pNeg pNo pYes err d : Nat)
    (affine : (c+r)*pYes + (y-r)*pNeg = (c+y)*pNo)
    (goodYes : d ≤ pYes+err) (goodNo : pNo ≤ err) :
    (c+r)*d ≤ (2*c+r+y)*err := by
  have a := Nat.mul_le_mul_left (c+r) goodYes
  have b := Nat.mul_le_mul_left (c+y) goodNo
  rw [Nat.mul_add] at a
  rw [show 2*c+r+y = (c+y)+(c+r) by omega, Nat.add_mul (c+y) (c+r) err]
  omega

-- Bound needed after taking M >= 2048 and r/M <= 1/64.
theorem paddingGap : 25 * 27^2 < 9 * 32^2 * 2 := by decide

-- H4 (-1,1,1,1) = (1,-1,-1,-1), with denominators cleared.
theorem copyTensor :
    ((-1: Int)+1+1+1, (-1: Int)-1+1-1, (-1: Int)+1-1-1, (-1: Int)-1-1+1) =
    (2, -2, -2, -2) := by decide

#print axioms walshBit
#print axioms twoTrials
#print axioms eightEdges
#print axioms riskBound
#print axioms paddingGap
#print axioms copyTensor
end ForrelationAudit
